import Erdos195.TideReach

/-!
# Logarithmic cost of an odd chord

In each node only the more expensive of its two children matters. At the
next level we may square the *unspent* part of the spatial margin. Thus
the cost of allowing many local turns is logarithmic, with discount 1/2.
No bound on any infinite line is assumed in this finite lemma.
-/

namespace Erdos195.Surge
open Tide Chord Beacon

noncomputable def toll (w : Board) := Nat.clog 2 ((w.starts 4).card + 1)

noncomputable def cost (w : Board) : ℕ → ℝ
  | 0 => 0
  | n+1 => toll w + max (cost (w.down 0) n) (cost (w.down 1) n) / 2

variable {w : Board} {G u : ℤ} {n P : ℕ}

theorem cost_nonneg (w : Board) (n : ℕ) : 0 ≤ cost w n := by
  induction n generalizing w with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost]
    exact add_nonneg (by positivity)
      (div_nonneg ((ih _).trans (le_max_left _ _)) (by norm_num))

private theorem child_cost (w : Board) (n : ℕ) (r : ℤ) (hr : 0 ≤ r) (hr' : r < 2) :
    cost (w.down r) n ≤ 2*(cost w (n+1) - toll w) := by
  have he : cost (w.down r) n ≤ max (cost (w.down 0) n) (cost (w.down 1) n) := by
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [cost]
  linarith

private theorem resize {b v B U : ℤ} (h : Cross w b v G)
    (e : B*(B*U) = b*(b*v)) : Cross w B U G := by
  unfold Cross
  rw [e]
  exact h

/-- The factor 2^P pays for the worst single path, not the sum over descendants.
The gap allowed at depth n is doubly exponential in n for u ≥ 2. -/
theorem reach (hp : Function.Injective w.p) (h4 : w.Sealed)
    (hg : 1 ≤ G) (hu : 1 ≤ u) (hz : u*G ≤ 2*u^(2^n:ℕ))
    (hf : 7 + cost w n ≤ (P : ℝ)) : Cross w (2^P) u G := by
  induction n generalizing w G u P with
  | zero =>
    intro x y ho hw _ _ f hx
    have hm : G ≤ 2^P*(2^P*u)*G := by
      have h : (1:ℤ) ≤ 2^P := one_le_pow₀ (by decide)
      have ha : 1 ≤ 2^P*u := by nlinarith
      have := mul_le_mul_of_nonneg_right
        (show 1 ≤ 2^P*(2^P*u) by nlinarith) (by omega : 0 ≤ G)
      simpa using this
    have := abs_le.mp hw
    norm_num at hz
    have hG : G ≤ 2 := by nlinarith
    apply f.unit hp (by decide : (0:ℤ)<1) one (by decide) x y (y-x)
      ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by ring) ho _ hx
    rw [abs_le]
    omega
  | succ n ih =>
    let m := toll w + 7
    have ht : m ≤ P := by
      have he := child_cost w n 0 le_rfl (by decide)
      have ha := cost_nonneg (w.down 0) n
      have he' : (toll w : ℝ) + 7 ≤ P := by linarith
      exact_mod_cast he'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    let b : ℤ := 2^m
    let v : ℤ := 2^k*(2^k*u)
    have h₀ : (1:ℤ) ≤ 2^k := one_le_pow₀ (by decide)
    have hv : u ≤ v := by
      have h₁ : u ≤ 2^k*u := by nlinarith
      unfold v
      nlinarith
    have hs : 48*(((w.starts 4).card:ℤ)+1) ≤ b := by
      have he : ((w.starts 4).card:ℤ)+1 ≤ 2^toll w := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) _
      unfold b m
      rw [pow_add]
      linarith
    have hb : 64 ≤ b := by
      have h : (1:ℤ) ≤ 2^toll w := one_le_pow₀ (by decide)
      unfold b m
      rw [pow_add]
      linarith
    apply resize (b := b) (v := v) _ (by unfold b v; rw [pow_add]; ring)
    apply cross_step hp h4 hg hb hs (by omega)
    intro z h₁ h₂ r hr hr'
    have h₃ : u*z ≤ G := by
      have he : u ≤ b*v := by nlinarith
      exact (mul_le_mul_of_nonneg_right he (by omega : 0 ≤ z)).trans h₂
    have h₄ := mul_le_mul_of_nonneg_left h₃ (by omega : 0 ≤ u)
    rw [pow_succ' 2 n,pow_mul,pow_two] at hz
    apply resize (b := 2^(1+m+k+k)) (v := u*u) _
      (by unfold b v; simp only [pow_add,pow_one]; ring)
    refine ih (child_inj hp r) (h4.down r) h₁ (by nlinarith) (by linarith) ?_
    have he := child_cost w n r hr hr'
    unfold m at hf ⊢
    push_cast at hf ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (toll w)]

end Erdos195.Surge
