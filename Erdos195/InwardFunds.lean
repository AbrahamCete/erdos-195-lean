import Erdos195.InwardView

/-!
# Paying for a polynomial window under dyadic restriction

The relevant scale is the physical mesh to the power K+1. A fixed
number of spare bits can be used up on restriction, or recovered by
a multiplicative increase in the physical threshold.
-/

namespace Erdos195.Inward.View

variable {K m n : ℕ} {v : View K} {T U : ℤ}

theorem mesh (v : View K) : v.d ≤ v.d^(K+1) :=
  le_self_pow₀ (show 1 ≤ v.d from v.step) (by omega)

def Funds (v : View K) (T : ℤ) (m : ℕ) := (v.d*2^m)^(K+1) ≤ T

theorem Funds.weaken (h : v.Funds T m) (hm : n ≤ m) : v.Funds T n := by
  have := v.step
  exact (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hm) this.le)
    (K+1)).trans h

theorem Funds.pay (h : v.Funds T m) : v.d^(K+1) ≤ T := by
  simpa only [Funds,pow_zero,mul_one] using h.weaken (Nat.zero_le m)

theorem Funds.child (h : v.Funds T (m+1)) (j : ℤ) : (v.down j).Funds T m := by
  change (v.d*2*2^m)^(K+1) ≤ T
  rwa [mul_assoc,← pow_succ']

theorem Funds.recover (h : v.Funds T m) (j : ℤ) (hw : K+1 ≤ n) (hu : 2^n*T ≤ U) :
    (v.down j).Funds U m := by
  have hp := v.step
  have hh : 0 ≤ T := (show 0 ≤ v.d^(K+1) by positivity).trans h.pay
  change (v.d*2*2^m)^(K+1) ≤ U
  rw [show v.d*2*2^m = 2*(v.d*2^m) by ring,mul_pow]
  exact (mul_le_mul (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hw) h
    (by positivity) (by positivity)).trans hu

end Erdos195.Inward.View
