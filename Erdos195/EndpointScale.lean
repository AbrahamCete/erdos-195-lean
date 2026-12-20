import Erdos195.EndpointFans
import Erdos195.ShortResult

/-! # Room for a square-root fan around a polylogarithmic triple -/

namespace Erdos195.Endpoint

def price (k : ℕ) := (k+1)^2 * (Nat.log 2 (k+1)+1)^2

def reach (k : ℕ) := Nat.sqrt (2^k / 100)

theorem covered (k : ℕ) (h : 0 < reach k) :
    margin (reach k) ≤ (2:ℤ)^k := by
  have hh : reach k * reach k ≤ 2^k / 100 := Nat.sqrt_le _
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 100)] at hh
  have hl : reach k ≤ reach k*reach k := Nat.le_mul_of_pos_right _ h
  have hl' : (reach k:ℤ) ≤ reach k*reach k := by exact_mod_cast hl
  have hh' : (reach k:ℤ)*reach k*100 ≤ 2^k := by exact_mod_cast hh
  unfold margin toll
  rw [sq]
  omega

theorem plenty (m : ℕ) :
    ∃ B, ∀ k ≥ B, m * price k + 1 ≤ reach k := by
  let C := (16*m+1)^2 * 100
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 8
    (by norm_num : (1:ℝ) < 2)).const_mul (C:ℝ)
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (ht.eventually_lt_const zero_lt_one)
  refine ⟨N+1,fun k hk => ?_⟩
  have h₀ : 0 < k := by omega
  have h₁ : (C:ℝ) * ((k:ℝ)^8 / 2^k) < 1 := hN k (by omega)
  rw [← mul_div_assoc, div_lt_one (by positivity)] at h₁
  have h₂ : C * k^8 < 2^k := by exact_mod_cast h₁
  have hl : price k ≤ (2*k)^2 * (2*k)^2 := by
    have := Nat.log_lt_self 2 (show k+1 ≠ 0 by omega)
    unfold price
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
  have he : m * price k + 1 ≤ (16*m+1) * k^4 := by
    have h₃ : 1 ≤ k^4 := Nat.one_le_of_lt (by positivity)
    have h₄ := Nat.mul_le_mul_left m hl
    rw [show m*((2*k)^2 * (2*k)^2) = 16*m*k^4 by ring] at h₄
    rw [Nat.add_mul,one_mul]
    omega
  rw [reach,Nat.le_sqrt,Nat.le_div_iff_mul_le (by decide : 0 < 100)]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul he he))
  rw [show (16*m+1)*k^4*((16*m+1)*k^4)*100 = C*k^8 by unfold C;ring]
  exact h₂.le

end Erdos195.Endpoint
