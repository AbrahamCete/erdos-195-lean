import Erdos195.CrossingGrid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # A power saving for the number of cuts with few crossings -/

open Finset

namespace Erdos195.Travel

/-- Count a weight on the integer thresholds in `[a,a+N)`. -/
def mass (f : ℤ → ℕ) (a : ℤ) (N : ℕ) : ℕ :=
  ∑ i ∈ range N, f (a+(i:ℤ))

theorem mass_split (f : ℤ → ℕ) (a : ℤ) (N M : ℕ) :
    mass f a (N+M) = mass f a N + mass f (a+N) M := by
  simp [mass,sum_range_add,add_assoc]

theorem mass_blocks (f : ℤ → ℕ) (a : ℤ) (R k : ℕ) :
    mass f a (R*k) = ∑ i ∈ range R, mass f (a+(i:ℤ)*k) k := by
  induction R with
  | zero => simp [mass]
  | succ R ih =>
    rw [Nat.succ_mul, mass_split, ih, sum_range_succ, Nat.cast_mul]

theorem mass_cap {f : ℤ → ℕ} (a : ℤ) (N cap : ℕ)
    (hf : ∀ i : ℕ, i < N → f (a+i) ≤ cap) : mass f a N ≤ N * cap := by
  unfold mass
  calc
    _ ≤ ∑ _ ∈ range N, cap := sum_le_sum (fun i hi => hf i (mem_range.mp hi))
    _ = _ := by simp

variable {n R : ℕ} {p : Ranking} {L H : ℤ}

/-- The bound is uniform over gaps in the ranks and values outside the
sampling interval. Each generation can keep at most `R-1` children. -/
theorem Grid.porous (hg : Grid n R) (hp : Function.Injective p)
    (hc : Clean p L H) {f : ℤ → ℕ} (hf : ∀ x, f x ≤ 1)
    (hz : ∀ x : ℤ, Pack p L H x (x+1) 0 n → f x = 0)
    (k j : ℕ) (a : ℤ) (hl : L ≤ a) (hh : a+((R^j*k:ℕ):ℤ) ≤ H) :
    mass f a (R^j*k) ≤ (R-1)^j*k := by
  induction j generalizing a with
  | zero =>
    simpa using mass_cap (f := f) a k 1 (fun _ _ => hf _)
  | succ j ih =>
    rw [pow_succ', mul_assoc, Nat.cast_mul] at hh
    rw [pow_succ', mul_assoc, mass_blocks, pow_succ', mul_assoc]
    let w := R^j*k
    by_cases hw : w = 0
    · change ∑ i ∈ range R, mass f (a+(i:ℤ)*w) w ≤ _
      simp [hw,mass]
    have hw' : 0 < (w:ℤ) := by omega
    obtain ⟨i,hi,hold⟩ := hg.2 hp hc a w hl hw' hh
    let B (i : ℕ) := mass f (a+(i:ℤ)*w) w
    have hi' : i ∈ range R := mem_range.mpr hi
    have B0 : B i = 0 := by
      apply sum_eq_zero
      intro q hq
      have hq' := mem_range.mp hq
      exact hz _ (hold.narrow (by omega) (by omega))
    change (∑ i ∈ range R, B i) ≤ (R-1)*((R-1)^j*k)
    rw [← add_sum_erase _ _ hi', B0, zero_add]
    calc
      _ ≤ ∑ _ ∈ (range R).erase i, (R-1)^j*k := by
        apply sum_le_sum
        intro z hz'
        have hzr := mem_range.mp (mem_of_mem_erase hz')
        apply ih
        · exact hl.trans (le_add_of_nonneg_right (by positivity))
        · change a+(z:ℤ)*w+w ≤ H
          rw [add_assoc, ← add_one_mul]
          exact le_trans (add_le_add_right
            (mul_le_mul_of_nonneg_right (by omega) hw'.le) _) hh
      _ = _ := by simp [card_erase_of_mem hi']

/-- The factor tends uniformly to zero. This explicit version needs no
asymptotic notation and no optimized value of the van der Waerden numbers. -/
theorem Grid.ratio (hg : Grid n R) (d : ℕ) :
    (d+1)*(R-1)^(d*(R-1)) ≤ R^(d*(R-1)) := by
  let r := R-1
  have hr : r+1 = R := by have := hg.1; omega
  have grow (j : ℕ) : (r+j)*r^j ≤ r*R^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ ((r+j)*r^j)*R := by
          rw [← hr,pow_succ]
          nlinarith [Nat.zero_le (j*r^j)]
        _ ≤ _ := by rw [pow_succ,← mul_assoc]; exact Nat.mul_le_mul_right _ ih
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r by have := hg.1; omega)
  rw [← mul_assoc,show r*(d+1) = r+d*r by ring]
  exact grow _

end Erdos195.Travel
