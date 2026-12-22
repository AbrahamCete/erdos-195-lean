import Erdos195.SurfDrift

/-! # A fixed small stopping budget pays every row size -/

namespace Erdos195.Surf
open Finset Filter

variable {b n i h : ℕ} {C : ℝ} {Z : Stop}

theorem clean_sum (b : ℕ) : Summable (base b) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 7/8)
    (by norm_num)).mul_left (8^b)

private theorem cube_bound (n h : ℕ) :
    ((n:ℝ)+h+1)^2*(n+h) ≤ 8*((h:ℝ)+1)^3*(1+(n:ℝ)^3) := by
  apply le_trans (show ((n:ℝ)+h+1)^2*(n+h) ≤ ((n:ℝ)+h+1)^3 by
    rw [pow_succ _ 2];exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  by_cases hn : n=0
  · rw [hn];push_cast
    linarith [pow_nonneg (by positivity : 0 ≤ (h:ℝ)+1) 3]
  have hg : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have ht : (n:ℝ)+h+1 ≤ 2*((h:ℝ)+1)*n := by nlinarith
  apply (pow_le_pow_left₀ (by positivity) ht 3).trans
  rw [mul_pow,mul_pow,show (2:ℝ)^3=8 by norm_num]
  gcongr;linarith

theorem dirty_sum (b h : ℕ) (hC : 1 ≤ C) :
    Summable fun i => fee b h C i*((i:ℝ)+h) := by
  have ht := summable_pow_mul_geometric_of_norm_lt_one 3
    (by rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 7/8)];norm_num :
      ‖(7/8:ℝ)‖ < 1)
  have he := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)
  apply ((he.add ht).mul_left ((8:ℝ)^b*C*8*((h:ℝ)+1)^3)).of_nonneg_of_le
    (fun i => mul_nonneg (fee_pos hC _ _ _) (by positivity))
  intro i
  have hh : 0 ≤ C := by linarith
  have hu := mul_le_mul_of_nonneg_left (cube_bound i h)
    (by positivity : (0:ℝ) ≤ 8^b*(7/8)^i*C)
  unfold fee bill base
  linarith

/-- All terminal choices and all translations can use the same fund. -/
theorem fund (b h : ℕ) (hC : 1 ≤ C) {D : ℝ} (hd : 1 ≤ D) :
    ∃ B : ℕ, ∃ E : ℝ, 2 ≤ E ∧
      ∀ Z : Stop, E*Z.size ≤ 1 → ∀ N,
        D*(∑ i ∈ Ico B N, loss b h C Z i) ≤ 1/4 := by
  have hd' : 0 < D := by linarith
  obtain ⟨s,hs⟩ := summable_iff_vanishing.mp ((clean_sum b).mul_left D)
    (Set.Iio (1/8)) (Iio_mem_nhds (by norm_num))
  let t (i : ℕ) := fee b h C i*((i:ℝ)+h)
  have ht (i : ℕ) : 0 ≤ t i := mul_nonneg (fee_pos hC _ _ _) (by positivity)
  have ht' : Summable t := dirty_sum b h hC
  refine ⟨s.sup id+1, 2+8*D*(∑' i, t i), le_add_of_nonneg_right
    (mul_nonneg (by positivity) (tsum_nonneg ht)),?_⟩
  intro Z hZ N
  have hc : D*(∑ i ∈ Ico (s.sup id+1) N, base b i) ≤ 1/8 := by
    rw [mul_sum]
    exact le_of_lt (hs _ (disjoint_left.mpr fun i hi hi' =>
      (show s.sup id < i from (mem_Ico.mp hi).1).not_ge (le_sup (f := id) hi')))
  have hh : (∑ i ∈ Ico (s.sup id+1) N, extra b h C Z i) ≤
      (∑' i, t i)*Z.size := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := range N)
      (fun i hi => mem_range.mpr (mem_Ico.mp hi).2) (fun _ _ _ => extra_pos hC _ _ _ _)) ?_
    exact (collected hC b h Z N).trans
      (mul_le_mul_of_nonneg_right (ht'.sum_le_tsum _ (fun i _ => ht i)) Z.size_nonneg)
  unfold loss
  rw [sum_add_distrib]
  linarith [mul_le_mul_of_nonneg_left hh hd'.le,Z.size_nonneg]

end Erdos195.Surf
