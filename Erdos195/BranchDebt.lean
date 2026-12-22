import Erdos195.BranchMass

/-! # A summable bank of dyadic discounts -/

namespace Erdos195.Branch.Budget
open Surge Finset

def goal (M : Budget) (k : ℕ) := k+17+M.rate (k+17)
def tier (M : Budget) (y : ℕ) : ℤ := 256*M.scale*2^y
noncomputable def debt (M : Budget) (y : ℕ) : ℝ :=
  ∑' k : ℕ, ((M.goal k-y : ℕ) : ℝ) / 2^k

variable (M : Budget)

theorem tier_succ (y : ℕ) : M.tier (y+1) = 2*M.tier y := by unfold tier;rw [pow_succ];ring

theorem afford {k y : ℕ} (hm : 0 ≤ M.scale) (h : M.goal k ≤ y) :
    128*fee M (k+17) ≤ M.tier y := by
  unfold goal at h
  have hr := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show M.rate (k+17) ≤ y by omega)
  have hk := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show k+17 ≤ y by omega)
  unfold tier fee
  linarith [mul_le_mul_of_nonneg_left (add_le_add hk hr) hm]

theorem sum_goal : Cheap M.goal := by
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
    (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have h₂ := summable_geometric_two.mul_left 17
  have h₃ := ((summable_nat_add_iff 17).mpr (show
    Summable (fun j => (M.rate j : ℝ)/2^j) from M.cheap)).mul_left (2^17:ℝ)
  apply ((h₁.add h₂).add h₃).congr
  intro j
  simp only [goal,pow_one,Nat.cast_add,Nat.cast_ofNat,div_pow,one_pow,pow_add]
  field_simp

private theorem finite (y : ℕ) :
    Summable (fun k : ℕ => ((M.goal k-y : ℕ) : ℝ) / 2^k) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun k =>
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le (M.goal k) y) (by positivity))
      M.sum_goal

theorem nonneg (y : ℕ) : 0 ≤ M.debt y := tsum_nonneg fun _ => by positivity

/-- A stop caused by the fee, as opposed to a truncated branch,
pays for the full mass of that node. -/
theorem drop (y k : ℕ) :
    (if y < M.goal k then (1:ℝ) else 0)/2^k ≤ M.debt y - M.debt (y+1) := by
  unfold debt
  rw [←(M.finite y).tsum_sub (M.finite (y+1))]
  refine le_trans ?_ (((M.finite y).sub (M.finite (y+1))).le_tsum k ?_)
  · simp only [←sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    split
    · have h : M.goal k-y = M.goal k-(y+1)+1 := by omega
      rw [h,Nat.cast_add,Nat.cast_one]
      linarith
    · simp [Nat.sub_eq_zero_of_le (show M.goal k ≤ y by omega),
        Nat.sub_eq_zero_of_le (show M.goal k ≤ y+1 by omega)]
  · intro j _
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_right (by exact_mod_cast
      (show M.goal j-(y+1) ≤ M.goal j-y by omega)) (by positivity)

theorem small {ε : ℝ} (h : 0 < ε) : ∃ y, M.debt y < ε := by
  let f (k : ℕ) := (M.goal k : ℝ)/2^k
  obtain ⟨J,hj⟩ := ((tendsto_sum_nat_add f).eventually (gt_mem_nhds h)).exists
  have hsum : Summable (fun i => f (i+J)) := (summable_nat_add_iff J).mpr M.sum_goal
  let y := M.goal J
  refine ⟨y,?_⟩
  unfold debt
  rw [←(M.finite y).sum_add_tsum_nat_add J]
  have hz (i : ℕ) (hi : i ∈ range J) : M.goal i ≤ y := by
    have := mem_range.mp hi
    exact Nat.add_le_add (by omega) (M.mono (by omega))
  rw [sum_eq_zero (s := range J) (fun i hi => by
    simp [Nat.sub_eq_zero_of_le (hz i hi)]),zero_add]
  exact lt_of_le_of_lt (Summable.tsum_le_tsum (fun i => div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.sub_le (M.goal (i+J)) y) (by positivity))
    ((summable_nat_add_iff J).mpr (M.finite y)) hsum) hj

end Erdos195.Branch.Budget
