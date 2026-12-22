import Erdos195.SurfFlux

/-! # Common-step packs at every iterated logarithmic threshold -/

namespace Erdos195.Surf
open Shoal

/-- At height 1 this is `(j+1) (1+⌊log₂(j+1)⌋)²`.
Every additional iteration moves the square one logarithm further. -/
def price : ℕ → ℕ → ℕ
  | 0,j => (j+1)^2
  | h+1,j => (j+1)*price h (Nat.log 2 (j+1))

theorem price_pos (h j : ℕ) : 0 < price h j := by
  induction h generalizing j with
  | zero => rw [price];positivity
  | succ h ih => rw [price];exact Nat.mul_pos (by omega) (ih _)

theorem price_mono (h : ℕ) : Monotone (price h) := by
  induction h with
  | zero =>
    intro i j hij
    rw [price,price]
    gcongr
  | succ h ih =>
    intro i j hij
    rw [price,price]
    exact Nat.mul_le_mul (by omega) (ih (Nat.log_mono_right (by omega)))

theorem price_sum (h : ℕ) : Summable (fun j => 1/(price h j:ℝ)) := by
  induction h with
  | zero =>
    simpa only [price,Nat.cast_pow] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
  | succ h ih =>
    let f (n : ℕ) : ℝ := 1/((n:ℝ)*price h (Nat.log 2 n))
    have hg : Summable f := by
      apply (summable_condensed_iff_of_nonneg (fun _ => by unfold f;positivity) ?_).mp
      · refine ih.congr fun k => ?_
        unfold f
        rw [Nat.log_pow (by decide : 1 < 2),Nat.cast_pow,Nat.cast_ofNat]
        field_simp
      intro i j hi hij
      unfold f
      have := price_pos h (Nat.log 2 i)
      gcongr
      exact price_mono _ (Nat.log_mono_right hij)
    refine ((summable_nat_add_iff 1).mpr hg).congr fun j => ?_
    unfold f;rw [price,Nat.cast_mul]

theorem Strong.many {F : ℕ → ℕ → Pattern} (w : Strong F) (L N h M J : ℕ) :
    ∃ j ≥ J, M*2^j < price h j*(sites (F L N) j).card := by
  obtain ⟨j,hj,hc⟩ := w.exceeds L N J ((price_sum h).mul_left (M:ℝ))
  have := price_pos h j
  rw [mul_one_div,flux,div_lt_div_iff₀ (by positivity) (by positivity),mul_comm _ (price h j:ℝ)] at hc
  exact ⟨j,hj,by exact_mod_cast hc⟩

end Erdos195.Surf
