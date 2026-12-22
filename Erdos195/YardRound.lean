import Erdos195.YardApproach

/-! # Rounding one further multiplier without losing any others -/

namespace Erdos195.Yard
open Erdos195.Helm Erdos195.Spar Erdos195.RayMerge

variable {M t s X Q n w u : ℕ} {P : ℕ → Prop}

/-- Add ternary digits to reach a multiple of u. The new common displacement
is short enough to move all the smaller multipliers at the same time. -/
theorem Drift.round (f : Drift M P) (h : M ≤ t) (p : 0 < u)
    (b : 2*u*w < 3^n) (a : P (u*t*3^n+w)) :
    ∃ k z : ℕ, u*z < 3^k ∧ P (u*(t*3^k+z)) := by
  obtain ⟨l,_,q⟩ := Keel.stretch (show 1<3 by decide) (by decide) (2*u)
  rw [one_pow,mul_one] at q
  let z := w*3^l/u+1
  have v : u*z ≤ w*3^l+u := by
    unfold z
    rw [mul_add,mul_one]
    exact Nat.add_le_add (Nat.mul_div_le ..) le_rfl
  have e : w*3^l ≤ u*z := by
    have := Nat.mod_lt (w*3^l) p
    have := Nat.div_add_mod (w*3^l) u
    unfold z
    rw [mul_add,mul_one];omega
  have r : 2*w*3^l ≤ 3^n*3^l :=
    Nat.mul_le_mul_right _ (le_trans (by rw [mul_right_comm];exact Nat.le_mul_of_pos_right _ p)
      b.le)
  have size : M ≤ u*t*3^n+w := calc
    _ ≤ t := h
    _ ≤ u*t := Nat.le_mul_of_pos_left _ p
    _ ≤ u*t*3^n := Nat.le_mul_of_pos_right _ (by positivity)
    _ ≤ _ := Nat.le_add_right ..
  have r' := f.pad size a l (u*z-w*3^l) (by omega)
  refine ⟨n+l,z,?_,?_⟩
  · rw [pow_add]
    have := Nat.le_mul_of_pos_left (3^l) (show 0<3^n by positivity)
    rw [mul_assoc 2] at r
    omega
  rw [show (u*t*3^n+w)*3^l+(u*z-w*3^l) = u*(t*3^(n+l)+z) by
    rw [add_mul,add_assoc,Nat.add_sub_of_le e,pow_add];ring] at r'
  exact r'

theorem Drift.aim (f : Drift M P) (h : M ≤ s) (v : P s)
    (l : s ≤ t) (p : 0 < u) :
    ∃ k z : ℕ, u*z < 3^k ∧ P (u*(t*3^k+z)) := by
  obtain ⟨n,w,b,a⟩ := f.approximate h v (show 3 ≤ 2*u+3 by omega)
    (l.trans (Nat.le_mul_of_pos_left t p))
  apply f.round (h.trans l) p _ a
  exact lt_of_le_of_lt (by gcongr;omega) b

end Erdos195.Yard
