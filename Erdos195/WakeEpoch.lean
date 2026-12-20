import Erdos195.WakeDual

/-! # A variation law for rank distributions over arbitrarily many octaves -/

namespace Erdos195.Wake
open Tide Finset

noncomputable section

def price (p : Ranking) (s u k : ℕ) := 786432 * cost (octave p (2^k)) s u

def change (p : Ranking) (T k : ℕ) :=
  |Outward.density p T (2^k) - Outward.density p T (2^(k+1))|

def allowance (p : Ranking) (s u : ℕ) (I : Finset ℕ) :=
  786432*((I.card:ℝ)/2^s + 128*load p I (s+s+u+3)/s)

variable {p : Ranking} {s u k : ℕ} {I : Finset ℕ}

theorem price_nonneg (p : Ranking) (s u k : ℕ) : 0 ≤ price p s u k :=
  mul_nonneg (by norm_num) (cost_nonneg _ _ _)

theorem epoch (p : Ranking) (s u : ℕ) (I : Finset ℕ) :
    ∑ k ∈ I, price p s u k ≤ allowance p s u I := by
  unfold price cost allowance
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one_div]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by norm_num)
  simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [total p I (s+s+u+3)]

/-- Rank thresholds can be selected independently after the order is known. -/
theorem variation (hp : Function.Injective p) (h : RayFree p)
    (hs : 0 < s) (hi : ∀ k ∈ I, s+s+18 ≤ k ∧ k < 2^u) (T : ℕ → ℕ) :
    ∑ k ∈ I, change p (T k) k ≤ allowance p s u I := by
  apply le_trans _ (epoch p s u I)
  exact sum_le_sum fun k hk =>
    oscillation ⟨hp,h.sealed k⟩ hs (hi k hk).1 (hi k hk).2 (T k)

/-- Both directions of comparison are available; no order is assumed
between the empirical distributions of consecutive blocks. -/
theorem travel {a b : ℕ} (hp : Function.Injective p) (h : RayFree p)
    (hs : 0 < s) (ha : s+s+18 ≤ a) (hab : a ≤ b) (hb : b ≤ 2^u) (T : ℕ) :
    |Outward.density p T (2^a) - Outward.density p T (2^b)| ≤
      ∑ k ∈ Ico a b, price p s u k := by
  rw [abs_sub_comm,← sum_Ico_sub (fun k : ℕ => Outward.density p T (2^k)) hab]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply sum_le_sum
  intro k hk
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  rw [abs_sub_comm]
  exact oscillation ⟨hp,h.sealed k⟩ hs (by omega) (by omega) T

end
end Erdos195.Wake
