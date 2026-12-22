import Erdos195.BranchLeaf

/-!
# The cost of stopping a branch

Trimming the left path by the supply of low bits and trimming the right
path by the maximum projection length consume strictly less than the
available mass. The remaining mass must be spent on genuine price stops.
-/

namespace Erdos195.Branch

noncomputable def mass (d r : ℕ) : ℝ :=
  1-(3/4:ℝ)^(d-15)-(1/2:ℝ)^(r-2)

theorem mass_le (d r : ℕ) : mass d r ≤ 1 := by
  unfold mass
  linarith [show (0:ℝ) ≤ (3/4)^(d-15) by positivity,
    show (0:ℝ) ≤ (1/2)^(r-2) by positivity]

theorem mass_zero {d r : ℕ} (h : d ≤ 15 ∨ r ≤ 2) : mass d r ≤ 0 := by
  unfold mass
  rcases h with h|h
  · rw [Nat.sub_eq_zero_of_le h,pow_zero,sub_self]
    exact sub_nonpos.mpr (by positivity)
  · rw [Nat.sub_eq_zero_of_le h,pow_zero]
    exact sub_nonpos.mpr (sub_le_self _ (by positivity))

theorem mass_split {d r : ℕ} (hd : 16 ≤ d) (hr : 3 ≤ r) :
    2*mass d r ≤ mass (d-1) (d-2) + mass (d+2) (r-1) := by
  let i := d-16
  let j := r-3
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 ≤ 3/4) i
  unfold mass
  rw [show d-15=i+1 by unfold i;omega,show r-2=j+1 by unfold j;omega,
    show d-1-15=i by unfold i;omega,show d-2-2=i+12 by unfold i;omega,
    show d+2-15=i+3 by unfold i;omega,show r-1-2=j by unfold j;omega]
  rw [pow_add _ i 1,pow_add _ j 1,pow_add _ i 12,pow_add _ i 3]
  linarith [show (0:ℝ) ≤ (3/4)^i by positivity]

theorem seed_mass : 1/2 < mass 23 5 := by norm_num [mass]

end Erdos195.Branch
