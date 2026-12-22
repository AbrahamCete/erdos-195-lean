import Erdos195.RillLattice

/-! # One signed odd factor survives all tariffs and all time cuts -/

namespace Erdos195.Rill
open Surge

variable {p : Ranking} {K J N j k I n : ℕ} {a f : ℕ → ℕ} {r d L M x z : ℤ}

theorem Hit.height (h : Hit p K r d z a J N L j k x) (hk : 0 < K) (hd : 0 < d)
    (hL : 1 ≤ L) : L*2^(a j)*(d*2^k) ≤ |x| := by
  have hx := left_ne_zero_of_mul h.side.ne'
  have hz := right_ne_zero_of_mul h.side.ne'
  have hv : 1 ≤ |z| := by rw [abs_eq_max_neg];omega
  apply le_trans _ (h.cost.bound hk (by rw [abs_eq_max_neg];omega))
  rw [abs_mul,abs_of_pos (by positivity : 0 < d*2^k)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hv) (by positivity)

theorem Hit.weaken (h : Hit p K r d z a J N L j k x) (ha : ∀ i, f i ≤ a i)
    (hi : I ≤ J) (hn : n ≤ N) (hm : 1 ≤ M) (hl : M ≤ L) :
    Hit p K r d z f I n M j k x := by
  refine ⟨hi.trans h.mesh,h.level,(mul_dvd_mul_left d (pow_dvd_pow _ hi)).trans h.base,
    h.side,h.cost.weaken (by positivity) ?_ (abs_nonneg x) le_rfl,hn.trans h.late,h.back⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul hl
    (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (ha _)) (by positivity) (by omega)) (abs_nonneg _)

def Fires (p : Ranking) (K : ℕ) (r d z : ℤ) := ∀ a : ℕ → ℕ, Cheap a →
  ∀ (J N : ℕ) (L : ℤ), 1 ≤ L → ∃ (j k : ℕ) (x : ℤ), Hit p K r d z a J N L j k x

private theorem combine (S : Finset ℤ) (h : ∀ z ∈ S, ¬ Fires p K r d z) :
    ∃ (a : ℕ → ℕ) (J N : ℕ) (L : ℤ), Cheap a ∧ 1 ≤ L ∧
      ∀ z ∈ S, ∀ j k x, ¬ Hit p K r d z a J N L j k x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,0,0,1,Branch.cheap_linear 0,le_rfl,by simp⟩
  | @insert z S _ ih =>
    have hh := h z (Finset.mem_insert_self _ _)
    unfold Fires at hh
    push Not at hh
    obtain ⟨a,ha,J,N,L,hL,hz⟩ := hh
    obtain ⟨f,I,n,M,hf,hM,hn⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    refine ⟨_,max J I,max N n,max L M,Branch.cheap_add ha hf,by omega,?_⟩
    intro w hw j k x hit
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact hz j k x (hit.weaken (fun i => by omega) (by omega) (by omega) hL (by omega))
    · exact hn w hw j k x (hit.weaken (fun i => by omega) (by omega) (by omega) hM (by omega))

theorem fixed (s : Setup K) (hp : Function.Injective p) (h4 : FourFree p) (hk : 0 < K)
    (r d : ℤ) (hd : 0 < d) :
    ∃ z : ℤ, |z| ≤ price s.Z ∧ z%2 = 1 ∧ Fires p K r d z := by
  by_contra! h
  let S := (Finset.Icc (-(price s.Z)) (price s.Z)).filter (fun z => z%2 = 1)
  have he : ∀ z ∈ S, ¬ Fires p K r d z := by
    intro z hz
    obtain ⟨hw,ho⟩ := Finset.mem_filter.mp hz
    exact h z (abs_le.mpr (Finset.mem_Icc.mp hw)) ho
  obtain ⟨a,J,N,L,ha,hL,hs⟩ := combine S he
  obtain ⟨z,j,k,x,hz,ho,hw⟩ := lattice s hp h4 hk r d hd ha J N hL
  exact hs z (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hz),ho⟩) j k x hw

/-- The factor bound depends on the exponent only. It is fixed before
the permutation, and the factor itself is fixed before the tariff. -/
theorem permutation (K : ℕ) (hk : 0 < K) :
    ∃ C : ℤ, 0 < C ∧ ∀ f : ℕ ≃ ℤ, HasMonotoneAP f 4 ∨ ∀ r d : ℤ, 0 < d →
      ∃ z : ℤ, |z| ≤ C ∧ z%2 = 1 ∧ Fires f.symm K r d z :=
  ⟨_,(setup K).cost,fun f => or_iff_not_imp_left.mpr fun h =>
    fixed (setup K) f.symm.injective ((fourFree_iff f).mpr h) hk⟩

/-- Plain powers, no auxiliary price or hitting predicate. -/
theorem near_square (hp : Function.Injective p) (h4 : FourFree p) (hk : 0 < K)
    (r d : ℤ) (hd : 0 < d) :
    ∃ z : ℤ, |z| ≤ price (setup K).Z ∧ z%2 = 1 ∧ ∀ (M N J : ℕ), ∃ (k : ℕ) (x : ℤ),
      J ≤ k ∧ d*2^J ∣ x-r ∧ 0 < x*z ∧ (M:ℤ) < |x| ∧
      let t := d*2^k*z
      (((M:ℤ)+1)*|t|)^(2*K) ≤ |x|^(K+1) ∧ N ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  obtain ⟨z,hz,ho,h⟩ := fixed (setup K) hp h4 hk r d hd
  refine ⟨z,hz,ho,?_⟩
  intro M N J
  clear hz
  have hl : 1 ≤ (M:ℤ)+1 := by omega
  obtain ⟨j,k,x,w⟩ := h _ (Branch.cheap_linear 0) J N _ hl
  have hv := le_mul_of_one_le_right (by omega : 0 ≤ (M:ℤ)+1) (Branch.Grid.step (k := j+0))
  have he := (le_mul_of_one_le_right (by positivity : 0 ≤ ((M:ℤ)+1)*2^(j+0))
    (show 1 ≤ d*2^k from mul_pos hd (by positivity))).trans (w.height hk hd hl)
  exact ⟨k,x,w.mesh.trans w.level,w.base,w.side,by omega,
    w.cost.weaken (by positivity) (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
      (abs_nonneg x) le_rfl,w.late,w.back⟩

end Erdos195.Rill
