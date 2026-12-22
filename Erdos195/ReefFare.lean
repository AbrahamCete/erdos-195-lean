import Erdos195.ReefGuide

/-! # A comparison budget with explicit dependence on the block length -/

namespace Erdos195.Reef

/-- Maximum ratio of consecutive physical meshes. -/
def ratio (N : ℕ) : ℤ := 2^33*2^N

/-- The short comparison can stop at the square of this scale. -/
def reach (N : ℕ) : ℤ := 2^(2*N+100)

def wide (N : ℕ) : ℤ := 2^33*reach N
def room (N : ℕ) : ℤ := 2^17*wide N*2^N
def alphabet (N : ℕ) : ℤ := 2^(2*N+200)

def allowance (N : ℕ) := Guide.cap N + 3 + 33 + 6 + N

theorem reach_eq (N : ℕ) : reach N = 2^100*2^N*2^N := by
  unfold reach
  rw [show 2*N+100=100+N+N by omega,pow_add _ (100+N),pow_add]

theorem wide_big (N : ℕ) : (2:ℤ)^33 ≤ wide N :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by decide : (1:ℤ) ≤ 2))

theorem room_big (N : ℕ) : (10:ℤ)^26 ≤ room N := by
  have := one_le_pow₀ (by decide : (1:ℤ) ≤ 2) (n := N)
  have he : (2:ℤ)^100 ≤ 2^(2*N+100) :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega)
  unfold room wide reach
  exact le_trans (by decide : (10:ℤ)^26 ≤ 2^17*(2^33*2^100)*1)
    (mul_le_mul (by gcongr) this (by decide) (by positivity))

theorem width (N : ℕ) : 5*ratio N ≤ wide N := by
  have := one_le_pow₀ (by decide : (1:ℤ) ≤ 2) (n := N)
  unfold ratio wide
  rw [reach_eq]
  nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (2:ℤ)^N)]

theorem margin (N : ℕ) : 32*(room N*ratio N) ≤ reach N*reach N := by
  unfold room ratio wide
  rw [reach_eq]
  ring_nf
  gcongr
  norm_num

theorem cover_steps (N : ℕ) : 2^33*(56000*wide N) ≤ alphabet N := by
  unfold wide reach alphabet
  rw [show 2*N+200=2*N+100+100 by omega,pow_add _ (2*N+100)]
  linarith [show 0 < (2:ℤ)^(2*N+100) by positivity]

theorem space (N : ℕ) : 56000*wide N + 2^N*(56000*wide N) ≤ room N := by
  have h : 0 < wide N := by have := wide_big N;omega
  have := le_mul_of_one_le_right h.le (one_le_pow₀ (by decide : (1:ℤ) ≤ 2) (n := N))
  unfold room;linarith

theorem depth (N : ℕ) : 112000*wide N ≤ room N := by
  have h : 0 < wide N := by have := wide_big N;omega
  have := le_mul_of_one_le_right h.le (one_le_pow₀ (by decide : (1:ℤ) ≤ 2) (n := N))
  unfold room;linarith

end Erdos195.Reef
