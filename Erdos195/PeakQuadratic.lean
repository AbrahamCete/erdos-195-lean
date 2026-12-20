import Erdos195.PeakCut
import Erdos195.PeakScale

/-!
# A quadratic deficit in every finite order of integers

Every actual split either has close-to-balanced sizes, has a large
balanced child, or pays for both children and the cross term. This
argument is independent of every four-avoidance hypothesis.
-/

open Finset

namespace Erdos195.Peak

variable {p : Ranking} {r s : ℤ} {W : Finset ℤ}

private theorem dominate {a b F : ℕ} (h : 37*a^2 ≤ 1600*F)
    (hu : 13*b ≤ 7*a) : a^2+2*a*b ≤ 90*F := by
  nlinarith only [h,Nat.mul_le_mul_right a hu,Nat.zero_le (a^2)]

private theorem unbalanced (hp : Function.Injective p) (h : Flip r s)
    (hu : 13*#(lane W 1 s) ≤ 7*#(lane W 1 r))
    (ih : ∀ i : ℤ, #(lane W 1 i)^2 ≤ #(lane W 1 i)+90*#(deficit p (lane W 1 i))) :
    #W^2 ≤ #W+90*#(deficit p W) := by
  rw [← lane_sum h W 1]
  by_cases hv : Balanced #(lane (lane W 1 r) 2 0) #(lane (lane W 1 r) 2 1)
  · have hh := dominate (balanced_child hp hv) hu
    nlinarith only [hh,ih s,lower p W h,Nat.zero_le (#(lane W 1 r))]
  · nlinarith only [ih r,ih s,charged hp W h hu hv]

private theorem combine (hp : Function.Injective p)
    (ih : ∀ i : ℤ, #(lane W 1 i)^2 ≤ #(lane W 1 i)+90*#(deficit p (lane W 1 i))) :
    #W^2 ≤ #W+90*#(deficit p W) := by
  by_cases h : Balanced #(lane W 1 0) #(lane W 1 1)
  · have := balanced hp h
    omega
  · unfold Balanced at h
    rcases not_and_or.mp h with hl | hr
    · exact unbalanced hp flip01 (le_of_not_ge hl) ih
    · exact unbalanced hp flip01.symm (le_of_not_ge hr) ih

private theorem bound (n : ℕ) (hp : Function.Injective p) (he : #W = n) :
    #W^2 ≤ #W+90*#(deficit p W) := by
  induction n using Nat.strong_induction_on generalizing p W with
  | h n ih =>
    by_cases hn : 1 < #W
    · obtain ⟨S,d,r,hd,hw,h0,h1⟩ := normalize hn
      have hs : #S = n := by rwa [hw,card_image_of_injective _ (inj hd _)] at he
      let q := p ∘ affine d r
      have hq : Function.Injective q := hp.comp (inj hd r)
      have each (i : ℤ) :
          #(lane S 1 i)^2 ≤ #(lane S 1 i)+90*#(deficit q (lane S 1 i)) := by
        apply ih _ _ hq rfl
        have hsum := lane_sum flip01 S 1
        by_cases hi : i = 0 ∨ i = 1
        · rcases hi with rfl | rfl <;> omega
        · have hnil : lane S 1 i = ∅ := by
            apply eq_empty_of_forall_notMem
            intro x hx
            have := (mem_lane.mp hx).2
            rw [bit_one] at this
            omega
          rw [hnil,card_empty]
          omega
      have hc := combine hq each
      have ht := transfer p hd r S
      rw [hw,card_image_of_injective _ (inj hd r)]
      exact hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)
    · rcases (show #W = 0 ∨ #W = 1 by omega) with hh | hh <;> rw [hh] <;> simp

/-- At least a 1/45 fraction of all unordered pairs in every finite
ranking have the reflection of the earlier point not already present
at the later point. -/
theorem quadratic (hp : Function.Injective p) (W : Finset ℤ) :
    #W*(#W-1) ≤ 90*#(deficit p W) := by
  have hh := bound _ hp (W := W) rfl
  by_cases hw : #W = 0
  · simp [hw]
  · have he : #W^2 = #W*(#W-1)+#W := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),sq]
    omega

end Erdos195.Peak
