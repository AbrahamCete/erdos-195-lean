import Erdos195.PrismBoxes

/-! # Half-grid rounding and separation -/

namespace Erdos195.Prism
open Mantissa

namespace Carry

/-- Equally spaced slopes, centred at zero so all `T+1` intercepts
agree on the entire old interval. -/
def slope (T q : ℕ) (x : ℤ) := (2*(q:ℤ)-T)*(2*x+1)

def plot (U T q : ℕ) (x : ℤ) := (slope T q x + 2*U) / (4*U)

variable {U T i j R : ℕ} {x : ℤ}

theorem error (hu : 0 < U) (t q : ℕ) (y : ℤ) :
    -(2*U:ℤ) ≤ slope t q y - 4*U*plot U t q y ∧
    slope t q y - 4*U*plot U t q y < 2*(U:ℤ) := by
  let z := slope t q y + 2*U
  have ha := Int.emod_add_mul_ediv z (4*U)
  have := Int.emod_nonneg z (show (4:ℤ)*U ≠ 0 by omega)
  have := Int.emod_lt_of_pos z (show (0:ℤ) < 4*U by omega)
  unfold plot
  unfold z at *
  omega

theorem initial (hu : 0 < U) (cost : T * R ≤ U) (hi : i ≤ T)
    (hx : mag x < R) : plot U T i x = 0 := by
  by_cases ht : T = 0
  · have : i = 0 := by omega
    subst i T
    simp only [plot, slope, Nat.cast_zero, mul_zero, sub_zero, zero_mul, zero_add]
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have h := abs_lt.mp (angle_old cost (show 0 < T by omega) hx)
  unfold angle at h
  have hs : -(2*U:ℤ) < slope T i x ∧ slope T i x < 2*(U:ℤ) := by
    have hl : -(T:ℤ) ≤ 2*(i:ℤ)-T := by omega
    have hr : 2*(i:ℤ)-T ≤ T := by omega
    unfold slope
    rcases le_total 0 (2*x+1) with g | g
    · have h₁ := Int.mul_le_mul_of_nonneg_right hl g
      have h₂ := Int.mul_le_mul_of_nonneg_right hr g
      rw [neg_mul] at h₁
      omega
    have h₁ := Int.mul_le_mul_of_nonneg_right hl (neg_nonneg.mpr g)
    have h₂ := Int.mul_le_mul_of_nonneg_right hr (neg_nonneg.mpr g)
    rw [neg_mul, mul_neg, mul_neg] at h₁
    rw [mul_neg, mul_neg] at h₂
    omega
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

theorem separate (hu : 0 < U) (hj : j < i)
    (he : plot U T i x - plot U T j x = 0) : mag x < U := by
  have h := sub_eq_zero.mp he
  have hg := error hu T i x
  have ht := error hu T j x
  rw [h] at hg
  have heq : slope T i x - slope T j x = 2*angle (i-j) x := by
    unfold angle slope
    rw [Nat.cast_sub hj.le]; ring
  exact angle_small (q := i-j) (by omega) (abs_lt.mpr ⟨by omega,by omega⟩)

end Carry
end Erdos195.Prism
