import Erdos195.PeakMidpoint

/-! # A quadratic bound at a balanced binary split -/

open Finset

namespace Erdos195.Peak

def Balanced (a b : ℕ) := 7*a ≤ 13*b ∧ 7*b ≤ 13*a

theorem imbalance {p : Ranking} (hp : Function.Injective p) (W : Finset ℤ) :
    4*#W^2+2*#W ≤ 8*#(deficit p W)+7*(#(lane W 1 0)^2+#(lane W 1 1)^2) := by
  have := account hp W
  have := ends_account p W
  have := four_tests p W
  have := fine_size W
  have := same_size W 1
  omega

private theorem squares {a b n : ℕ} (he : a+b = n) (h : Balanced a b) :
    200*(a^2+b^2) ≤ 109*n^2 := by
  obtain ⟨hl,hr⟩ := h
  subst n
  zify at hl hr ⊢
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

theorem balanced {p : Ranking} (hp : Function.Injective p) {W : Finset ℤ}
    (h : Balanced #(lane W 1 0) #(lane W 1 1)) :
    37*#W^2 ≤ 1600*#(deficit p W) := by
  have := squares (lane_sum flip01 W 1) h
  have := imbalance hp W
  omega

end Erdos195.Peak
