import Erdos195.SwellGate
import Erdos195.ShoalOdd

/-! # The strict exponent improvement, with no fractional powers -/

namespace Erdos195.Swell
open Erdos195.Span Shoal

/-- One batch doubles the gain over Q. -/
def batch : ℕ := 2^27

def notch : ℕ := 2^33

def size : ℕ := 80*batch+1

def gear (j : ℕ) := 2^(j+j/(notch-1))

theorem gentle : Gentle gear := by
  refine ⟨fun _ => one_le_pow₀ (by decide),fun m => ⟨2^(2*m),fun i => ?_⟩⟩
  unfold gear
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold notch;omega

theorem batch_gain : (2:ℝ)*(2^40)^batch ≤ factor^batch := by
  have he : factor = (1+1/2^27)*2^40 := by norm_num [factor,Q]
  have hg := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/2^27) batch
  have hh : (2:ℝ) ≤ (1+1/2^27)^batch := by
    refine le_trans ?_ hg
    norm_num [batch]
  rw [he,mul_pow]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem power_gain (b u : ℕ) :
    24*(2:ℝ)^(size*u) ≤ factor^(batch*u)*↑((2:ℤ)^bits b (batch*u+1)) := by
  push_cast
  have hh : (2:ℝ)^(u+40*batch*u) ≤ factor^(batch*u) := by
    rw [pow_add,mul_assoc 40,pow_mul (2:ℝ) 40, pow_mul _ batch, ←mul_pow, pow_mul]
    exact pow_le_pow_left₀ (by positivity) batch_gain u
  have hb : (24:ℝ)*2^(40*batch*u) ≤ 2^bits b (batch*u+1) := by
    apply le_trans (mul_le_mul_of_nonneg_right (by norm_num : (24:ℝ) ≤ 2^40)
      (by positivity : 0 ≤ (2:ℝ)^(40*batch*u)))
    rw [←pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold bits;ring_nf;omega
  refine le_trans ?_ (mul_le_mul hh hb (by positivity) (pow_pos factor_pos _).le)
  rw [←mul_assoc, mul_comm _ (24:ℝ),mul_assoc,←pow_add,
    show size*u = u+40*batch*u+40*batch*u by unfold size;ring]

theorem range_width (b u : ℕ) {X : ℤ} (hx : X < 2^(size*(u+1))) :
    4*((6*X.toNat:ℕ):ℝ) ≤
      factor^(batch*(u+1))*↑((2:ℤ)^bits b (batch*(u+1)+1)) := by
  have hp : (X.toNat:ℝ) ≤ 2^(size*(u+1)) := by
    have hh : (X.toNat:ℤ) ≤ 2^(size*(u+1)) := by
      have := pow_pos (by decide : (0:ℤ)<2) (size*(u+1));omega
    exact_mod_cast hh
  refine le_trans ?_ (power_gain b (u+1))
  push_cast
  linarith

end Erdos195.Swell
