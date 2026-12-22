import Erdos195.SurfReef

/-! # Summing the cost of the last failed split

At a fixed look-back `j`, all the differences of stopped proportions
sum to at most (j+h) times the total stopped mass.
-/

namespace Erdos195.Surf
open Erdos195.Span Finset Filter

variable {b n i h : ℕ} {C : ℝ} {Z : Stop}

private theorem move (Z : Stop) (n i : ℕ) :
    ∑ k ∈ range n, (hit Z (k+i)-hit Z k) ≤ i*Z.size := by
  have ha := sum_range_add (hit Z) n i
  have hb := sum_range_add (hit Z) i n
  rw [Nat.add_comm i n] at hb
  simp_rw [Nat.add_comm i] at hb
  have hh := sum_le_card_nsmul (range i) (fun k => hit Z (n+k))
    Z.size (fun _ _ => hit_size _ _)
  rw [card_range,nsmul_eq_mul] at hh
  have hl := sum_nonneg (s := range i) (f := hit Z) (fun _ _ => hit_nonneg _ _)
  rw [sum_sub_distrib];linarith

theorem shift (Z : Stop) (N h i : ℕ) :
    (∑ k ∈ range N, if i ≤ k then hit Z (k+h)-hit Z (k-i) else 0) ≤
      ((i:ℝ)+h)*Z.size := by
  rw [←sum_filter,show (range N).filter (i ≤ ·) = Ico i N by
    ext x;rw [mem_Ico,mem_filter,mem_range];tauto]
  rw [sum_Ico_eq_sum_range]
  have h₁ (x : ℕ) : i+x+h=x+(i+h) := by omega
  simp_rw [h₁,Nat.add_sub_cancel_left]
  simpa only [Nat.cast_add] using move Z (N-i) (i+h)

private theorem billable (C : ℝ) (b h : ℕ) (Z : Stop) (N : ℕ) :
    (∑ n ∈ range N, extra b h C Z n) = ∑ i ∈ range N, fee b h C i *
      ∑ n ∈ range N, if i ≤ n then hit Z (n+h)-hit Z (n-i) else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm (s := range N) (t := range N)]
  refine sum_congr rfl fun n hn => ?_
  have he : (range N).filter (· ≤ n) = range (n+1) := by
    ext i;rw [mem_filter,mem_range,mem_range]
    have := mem_range.mp hn;omega
  simp only [mul_ite,mul_zero,←sum_filter,he,extra]

theorem collected (hC : 1 ≤ C) (b h : ℕ) (Z : Stop) (N : ℕ) :
    (∑ n ∈ range N, extra b h C Z n) ≤
    (∑ i ∈ range N, fee b h C i*((i:ℝ)+h))*Z.size := by
  rw [billable,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (shift Z N h i) (fee_pos hC _ _ _)

end Erdos195.Surf
