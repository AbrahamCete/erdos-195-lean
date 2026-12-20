import Erdos195.Mantissa

/-! # Exact two-bit renormalization of a comparison -/

namespace Erdos195.Mantissa

theorem mag_div (x : ℤ) : mag (x/4) = mag x / 4 := by
  unfold mag
  split_ifs <;> omega

theorem sign_div (x : ℤ) : signBit (x/4) = signBit x := by
  unfold signBit
  split_ifs <;> omega

theorem log_div {m : ℕ} (hm : 64 ≤ m) : m.log2 = (m/4).log2 + 2 := by
  have ha := Nat.log2_self_le (show m/4 ≠ 0 by omega)
  have hb := Nat.lt_log2_self (n := m/4)
  rw [Nat.log2_eq_log_two (n := m)]
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_add]
    omega
  · rw [show (m/4).log2+2+1 = (m/4).log2+1+2 by omega, pow_add _ _ 2]
    omega

theorem head_div {m : ℕ} (hm : 64 ≤ m) : head m = head (m/4) := by
  have he : 4 ≤ (m/4).log2 := by
    by_contra! h
    have := (Nat.log2_lt (by omega : m/4 ≠ 0)).mp h
    omega
  have hw : width m = 4 * width (m/4) := by
    unfold width
    rw [log_div hm, show (m/4).log2+2-4 = (m/4).log2-4+2 by omega, pow_add, mul_comm]
    rfl
  unfold head
  rw [hw, Nat.div_div_eq_div_mul]

theorem stamp_div {x : ℤ} (hm : 64 ≤ mag x) : stamp x = stamp (x/4) + 2048 := by
  have hc : cell (mag x) = cell (mag x / 4) := by
    unfold cell
    rw [log_div hm, head_div hm]
    omega
  have ht : tier (mag x) = tier (mag x / 4) + 1 := by
    unfold tier
    rw [log_div hm]
    omega
  unfold stamp ticket
  rw [mag_div, sign_div, hc, ht]
  omega

theorem fav_div (k a : ℕ) : fav (a+2048) (k+2) = fav a k := by
  unfold fav
  split_ifs <;> omega

theorem edge_split {x y : ℤ} {k : ℕ}
    (h : x + 128 ≤ y ∨ 64 ≤ mag x ∧ 64 ≤ mag y) :
    edge (k+2) x y = edge k (x/4) (y/4) := by
  have hc (z : ℤ) : tier (mag (z/4)) < 2 ↔ mag z < 64 := by
    rw [small_tier, mag_div]
    omega
  by_cases hx : mag x < 64
  · have hy : ¬ mag y < 64 := by
      intro hy
      rcases h with h | h
      · rw [mag_lt] at hx hy; omega
      · omega
    rw [edge_high (stamp_lt_of_tier (lt_of_lt_of_le ((next_tier _).mpr hx)
          (not_lt.mp (mt (next_tier _).mp hy)))),
        edge_high (stamp_lt_of_tier (lt_of_lt_of_le ((hc _).mpr hx)
          (not_lt.mp (mt (hc _).mp hy))))]
  by_cases hy : mag y < 64
  · rw [edge_low (stamp_lt_of_tier (lt_of_lt_of_le ((next_tier _).mpr hy)
          (not_lt.mp (mt (next_tier _).mp hx)))),
        edge_low (stamp_lt_of_tier (lt_of_lt_of_le ((hc _).mpr hy)
          (not_lt.mp (mt (hc _).mp hx))))]
  have hf : x/2^(k+2) = x/4/2^k := by
    rw [Int.ediv_ediv_of_nonneg (by decide), pow_add, mul_comm]
    rfl
  simp [edge, stamp_div (not_lt.mp hx), stamp_div (not_lt.mp hy), fav_div, hf]

end Erdos195.Mantissa
