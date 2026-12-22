import Erdos195.RillBridge
import Erdos195.ReefFare

/-! # A comparison distance larger than the tested width by an exponential factor -/

namespace Erdos195.Atoll
open Reef

def coin : ℤ := 2^110
def span (N : ℕ) : ℤ := 2^(24*(N+80))
def far (N : ℕ) : ℤ := 2^(28*(N+80))
def room (N : ℕ) : ℤ := span N * 2^242 * 2^N
def strip (N : ℕ) : ℤ := 2^(N+9)
def colors : ℤ := 2^273

theorem plan : Rill.Plan 24 (2^24) (2^10) (2^28) coin :=
  ⟨⟨by decide,by decide,by decide⟩,rfl,by decide,by decide,by decide⟩

theorem count : Rill.price coin ≤ 2^240 := by decide

theorem large (N : ℕ) : 1 ≤ span N := one_le_pow₀ (by decide : (1:ℤ) ≤ 2)

theorem padded (N : ℕ) : 10*strip N ≤ span N := by
  calc
    _ ≤ 2^4*2^(N+9) :=
      mul_le_mul_of_nonneg_right (by decide : (10:ℤ) ≤ 2^4) (by positivity)
    _ ≤ _ := by
      unfold span
      rw [←pow_add]
      exact pow_le_pow_right₀ (by decide) (by omega)

theorem price_span (N : ℕ) : 2^33*(Rill.price coin * span N) ≤ 2^(24*(N+80)+273) := by
  rw [pow_add]
  change _ ≤ span N * 2^273
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right count (by have := large N;omega : 0 ≤ span N))
    (by positivity : 0 ≤ (2:ℤ)^33))
    (by rw [show (2:ℤ)^273=2^33*2^240 from pow_add _ 33 240];exact le_of_eq (by ring))

theorem reserved (N : ℕ) : 2*(2^N)*(Rill.price coin * span N) ≤ room N := by
  have he := mul_le_mul_of_nonneg_right count
    (by have := large N;omega : 0 ≤ span N)
  have := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(2:ℤ)^N)
  unfold room
  have hg := large N
  linarith [mul_nonneg (by positivity : 0 ≤ (2:ℤ)^N) (show 0 ≤ span N by omega)]

theorem rich (N : ℕ) : (10:ℤ)^26 ≤ room N :=
  le_trans (by decide : (10:ℤ)^26 ≤ 1*2^242*1)
    (mul_le_mul (mul_le_mul_of_nonneg_right (large N) (by positivity))
      (one_le_pow₀ (by decide : (1:ℤ) ≤ 2)) (by decide)
      (by have := large N;positivity))

theorem safe (N : ℕ) : 32*(room N*ratio N) ≤ far N := by
  have he : 32*(room N*ratio N) = (2:ℤ)^(24*(N+80)+280+2*N) := by
    unfold room ratio
    rw [show 24*(N+80)+280+2*N=24*(N+80)+(5+(242+33))+(N+N) by omega,
      pow_add _ (_ + (5+(242+33))),pow_add _ (24*(N+80)),pow_add _ 5,
      pow_add _ 242,pow_add _ N]
    change _ = span N * (2^5*(2^242*2^33))*(2^N*2^N)
    ring
  rw [he]
  unfold far
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem distant (N : ℕ) : 20*ratio N ≤ far N := by
  have h : 0 ≤ ratio N := by unfold ratio;positivity
  have := mul_le_mul_of_nonneg_right (rich N) h
  linarith [safe N]

end Erdos195.Atoll
