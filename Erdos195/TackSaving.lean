import Erdos195.TackTransport

/-! # Paying for a strict reduction in the exponent by integer powers

On a block of 809 the ratio gains at least 312302/262144; four
blocks more than double it. In 16K−9 steps there are at least 324
doublings, enough to pay for W¹⁸.
-/

namespace Erdos195.Tack

private theorem linear (n : ℕ) : (W+62*n)*W^n ≤ W*U^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ,←mul_assoc W]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by decide : 0 ≤ U))
    have hr : 0 ≤ W^n := pow_nonneg (by decide) _
    have h := mul_nonneg (Int.natCast_nonneg n) hr
    change (W+62*((n:ℤ)+1))*(W^n*W) ≤ (W+62*n)*W^n*(W+62)
    have e : (W+62*((n:ℤ)+1))*(W^n*W) + 3844*(n*W^n) =
        (W+62*n)*W^n*(W+62) := by ring
    apply le_of_le_of_eq _ e
    exact le_add_of_nonneg_right (mul_nonneg (by decide) h)

private theorem double {r : ℕ} (hr : (r:ℤ)=809) : 2*W^(r*4) ≤ U^(r*4) := by
  have hh := linear r
  rw [hr] at hh
  have h := pow_le_pow_left₀ (mul_nonneg (by decide : 0 ≤ W+62*(809:ℤ))
    (pow_nonneg (by decide) _)) hh 4
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul] at h
  apply Int.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < W) 4)
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by decide : W^4*2 ≤ (W+62*(809:ℤ))^4)
    (pow_nonneg (by decide) _)).trans h

set_option exponentiation.threshold 400 in
theorem overtake (r : ℕ) (hr : (r:ℤ)=809) (N : ℕ) (hn : r*4*324 ≤ N) :
    W^18*W^N ≤ U^N := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hs : W^18*W^(r*4*324) ≤ U^(r*4*324) := by
    rw [pow_mul W (r*4),pow_mul U (r*4)]
    apply le_trans (mul_le_mul_of_nonneg_right (by decide : W^18 ≤ (2:ℤ)^324)
      (pow_nonneg (pow_nonneg (by decide : 0 ≤ W) _) _))
    rw [←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by decide) (pow_nonneg (by decide) _)) (double hr) _
  rw [pow_add,pow_add,←mul_assoc]
  exact mul_le_mul hs (pow_le_pow_left₀ (by decide) (by decide : W ≤ U) _)
    (pow_nonneg (by decide) _) (pow_nonneg (by decide) _)

end Erdos195.Tack
