import Erdos195.HarbourDouble

/-!
# Sharp lower bound for weak reflection closure

The finite core does not depend on the binary order or on how the
support was constructed. Only pairs with both endpoints already present
and with a prescribed positive shape are used.
-/

namespace Erdos195.Harbour

open Sieve Ray Filter Finset

def Core (F : Set ℤ) (M : ℕ) := ∀ x : ℤ, 0 ≤ x → x ≤ (M:ℤ) → x ∈ F

variable {u : ℕ → ℕ} {D : Set ℕ}

/-- An absolute obstruction on the positive ray, containing a whole
progression of second points for one missing third point. -/
theorem burst_uniform (hm : Monotone u) (hu : ∀ t, u t ≤ t)
    (hs : Summable fun t => fee D (u t)) (A : Angle) (C : ℕ) :
    ∃ K : ℕ, ∀ (V : ℕ) e F, F.Finite → Core F (K*(V+1)) → Burst A V C D u e F := by
  let h := C*(2*A.width)
  let f (i : ℕ) := fee D (u i-h)
  let W : ℝ := A.width+1
  have hw : 1 ≤ W := by unfold W; linarith [(Nat.cast_nonneg (α := ℝ) A.width)]
  have hw₀ : 0 < W := by linarith
  obtain ⟨m,hh'⟩ := eventually_atTop.mp ((tendsto_sum_nat_add f).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / W by positivity)))
  refine ⟨A.width*2^m*2,?_⟩
  intro V e F hf hc
  let l := m+(V+1).log2+1
  have hh : ∑' i, f (i+l) < 1 / W := hh' l (by unfold l; omega)
  have hl : V ≤ 2^l := by
    have hu : V+1 < 2^((V+1).log2+1) :=
      (Nat.log2_lt (Nat.succ_ne_zero _)).mp (Nat.lt_succ_self _)
    exact (le_trans (by omega : V ≤ 2^((V+1).log2+1))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold l; omega)))
  have hb : A.width*2^l ≤ A.width*2^m*2*(V+1) := by
    unfold l
    rw [pow_succ,pow_add]
    exact le_trans (le_of_eq (by ring : A.width*(2^m*2^(V+1).log2*2) =
      A.width*2^m*2*2^(V+1).log2))
      (Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.succ_ne_zero _)))
  have hsum : Summable (fun i => f (i+l)) :=
    (summable_nat_add_iff l).mpr (trim_summable hs h)
  let v (n : ℕ) := 1 - W * ∑ i ∈ range n, f (i+l)
  have pay (n : ℕ) : f (n+l) ≤ v n ∧ v n ≤ 1 := by
    have hh' := hsum.sum_le_tsum (range (n+1)) (fun _ _ => (fee_pos _ _).le)
    rw [sum_range_succ] at hh'
    have h₀ : 0 ≤ ∑ i ∈ range n, f (i+l) :=
      sum_nonneg fun _ _ => (fee_pos _ _).le
    have h₁ : 0 < f (n+l) := fee_pos _ _
    have h₂ := (lt_div_iff₀ hw₀).mp (hh'.trans_lt hh)
    unfold v
    exact ⟨by nlinarith,by nlinarith⟩
  have hh₀ : h ≤ u l := by
    by_contra! hlt
    have h₀ : f l = 1 := by simp [f,Nat.sub_eq_zero_of_le hlt.le,fee,mask]
    have h₁ := hsum.sum_le_tsum (range 1) (fun _ _ => (fee_pos _ _).le)
    simp only [sum_range_one,zero_add] at h₁
    change f l ≤ _ at h₁
    rw [h₀] at h₁
    linarith [(lt_div_iff₀ hw₀).mp (h₁.trans_lt hh)]
  have scale (n : ℕ) : Scale A V C u h (n+l) :=
    ⟨Nat.lt_two_pow_self,hl.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)),
      hh₀.trans (hm (by omega)),hu _⟩
  by_contra hn
  have all (n : ℕ) : Pool D e F (u (n+l)-h) (A.width*2^(n+l)) (v n) := by
    induction n with
    | zero =>
      intro x hx hx' _
      apply hc _ hx
      exact le_trans (by push_cast; simpa using hx' : x ≤ ((A.width*2^l:ℕ):ℤ))
        (by exact_mod_cast hb)
    | succ n ih =>
      have he : v (n+1) = v n - W*f (n+l) := by
        unfold v
        rw [sum_range_succ,mul_add,sub_add_eq_sub_sub]
      rw [he,Nat.succ_add]
      exact double (scale n) hm hn (pay _).2 ih
  obtain ⟨B,hB⟩ := finite_bound hf
  obtain ⟨x,hx,hx'⟩ := outside (A := A) (Nat.sub_le _ _ |>.trans (hu (B+l)))
    (pay B).1 (all B)
  have := hB x hx
  have h₂ : ((B+l:ℕ):ℤ) < 2^(B+l) := by exact_mod_cast Nat.lt_two_pow_self (n := B+l)
  omega

theorem burst (hm : Monotone u) (hu : ∀ t, u t ≤ t)
    (hs : Summable fun t => fee D (u t)) (A : Angle) (V C : ℕ) :
    ∃ M : ℕ, ∀ e F, F.Finite → Core F M → Burst A V C D u e F := by
  obtain ⟨K,hK⟩ := burst_uniform hm hu hs A C
  exact ⟨_,hK V⟩

end Erdos195.Harbour
