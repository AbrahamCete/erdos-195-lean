import Erdos195.MantissaCheck
import Erdos195.MantissaStep
import Erdos195.MantissaFar

/-! # The 32-cell rule at every dyadic scale -/

namespace Erdos195.Mantissa

theorem step_pos {q : ℤ} {k : ℕ} (hq : q = 1 ∨ q = 3) : 0 < step q k := by
  have hp : 0 < q := by omega
  unfold step
  positivity

theorem step_split {q x y : ℤ} {k : ℕ} (hq : q = 1 ∨ q = 3) (hy : y = x + step q k) :
    x / 2^k % 2 ≠ y / 2^k % 2 := by
  rw [hy, step, Int.add_mul_ediv_right _ _ (by positivity)]
  omega

private theorem base {q : ℤ} {k : ℕ} (hq : q = 1 ∨ q = 3) (hk : k < 2)
    (a b c d : ℤ) (hb : b = a + step q k) (hc : c = b + step q k) (hd : d = c + step q k)
    (hv : valid k a b c d) : bend k a b c d = true := by
  by_cases hh : a < fence k ∧ -fence k ≤ d
  · exact finite_test hq (by omega) a b c d hb hc hd hh.1 hh.2 hv
  have hs : step q k ≤ 6 := by
    have hu : k = 0 ∨ k = 1 := by omega
    rcases hu with rfl | rfl <;> unfold step <;> omega
  have hp := step_pos (k := k) hq
  rw [fence, ite_eq_left hk] at hh
  exact far hk (by omega) (by omega) (by omega) (by omega) (by omega)
    (step_split hq hb) (step_split hq hc)

theorem all_scales {q : ℤ} (hq : q = 1 ∨ q = 3) (k : ℕ)
    (a b c d : ℤ) (hb : b = a + step q k) (hc : c = b + step q k) (hd : d = c + step q k)
    (hv : valid k a b c d) : bend k a b c d = true := by
  by_cases hl : k < 2
  · exact base hq hl a b c d hb hc hd hv
  obtain ⟨j, rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
  by_cases h : j < 5 ∧ a < 64 ∧ -64 ≤ d
  · rw [show (64:ℤ) = fence (j+2) by simp [fence]] at h
    exact finite_test hq (by omega) a b c d hb hc hd h.2.1 h.2.2 hv
  have hp := step_pos (k := j+2) hq
  have hn : 5 ≤ j ∨ 64 ≤ mag a ∧ 64 ≤ mag b ∧ 64 ≤ mag c ∧ 64 ≤ mag d := by
    have ha := mag_bounds a
    have hb' := mag_bounds b
    have hc' := mag_bounds c
    have hd' := mag_bounds d
    omega
  have ht : 5 ≤ j → 128 ≤ step q (j+2) := by
    intro hj
    have hw : (2:ℤ)^7 ≤ 2^(j+2) := pow_le_pow_right₀ (by decide) (by omega)
    rcases hq with rfl | rfl <;> unfold step <;> omega
  have hdiv : step q (j+2) = 4*step q j := by unfold step; rw [pow_add]; ring
  have hv' : valid j (a/4) (b/4) (c/4) (d/4) := by
    unfold valid
    simp only [mag_div]
    omega
  have ha := all_scales hq j _ _ _ _ (by omega) (by omega) (by omega) hv'
  unfold bend at ha ⊢
  rw [edge_split (x := a) (by omega), edge_split (x := b) (by omega),
    edge_split (x := c) (by omega)]
  exact ha
termination_by k

end Erdos195.Mantissa
