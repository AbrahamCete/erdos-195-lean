import Erdos195.SurfPlan

/-! # A charge only for the most recent unresolved split

The clean contribution drops by 7/8 at each test. A missed test costs
an additional geometric term, multiplied by the increase in stopped
mass over the remaining depth. This difference is essential: a
previously stopped cell cannot cost us again at every later width.
-/

namespace Erdos195.Surf
open Erdos195.Span Finset

noncomputable section

def base (b n : ℕ) : ℝ := 8^b*(7/8:ℝ)^n
def fee (b h : ℕ) (C : ℝ) (i : ℕ) := base b i * bill C h i
def extra (b h : ℕ) (C : ℝ) (Z : Stop) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), fee b h C i * (hit Z (n+h) - hit Z (n-i))
def loss (b h : ℕ) (C : ℝ) (Z : Stop) (n : ℕ) :=
  base b n + extra b h C Z n

variable {b n i h : ℕ} {C : ℝ} {Z : Stop}

theorem base_pos (b n : ℕ) : 0 < base b n := by unfold base;positivity
theorem fee_pos (hC : 1 ≤ C) (b h i : ℕ) : 0 ≤ fee b h C i := by
  have hc : 0 ≤ C := by linarith
  exact mul_nonneg (base_pos _ _).le (by unfold bill;positivity)

theorem extra_pos (hC : 1 ≤ C) (b h : ℕ) (Z : Stop) (n : ℕ) :
    0 ≤ extra b h C Z n :=
  sum_nonneg fun i _ => mul_nonneg (fee_pos hC _ _ _)
    (sub_nonneg.mpr (hit_mono Z (by omega)))

theorem loss_pos (hC : 1 ≤ C) (b h : ℕ) (Z : Stop) (n : ℕ) :
    0 ≤ loss b h C Z n := add_nonneg (base_pos _ _).le (extra_pos hC _ _ _ _)

theorem loss_trivial (hC : 1 ≤ C) (hn : n ≤ b) : 1 ≤ loss b h C Z n := by
  have he : 1 ≤ base b n := by
    refine le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 7) (n := n)) ?_
    unfold base
    rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    gcongr;norm_num
  exact he.trans (le_add_of_nonneg_right (extra_pos hC _ _ _ _))

theorem base_next (b n : ℕ) : base b (n+1) = 7/8*base b n := by
  unfold base;rw [pow_succ];ring

theorem hit_split (Z : Stop) (i : ℕ) :
    avg 3 (fun r => hit (Z.part 3 r) i) = hit Z (i+1) := by
  unfold hit
  rw [Z.split,show 3*(i+1) = 3+3*i by omega]

theorem extra_next (b h : ℕ) (C : ℝ) (Z : Stop) (n : ℕ) :
    extra b h C Z (n+1) = avg 3 (fun r => extra b h C (Z.part 3 r) n) +
      fee b h C (n+1) * (hit Z (n+1+h)-hit Z 0) := by
  unfold extra
  rw [sum_range_succ, Nat.sub_self,avg_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [avg_mul,avg_sub,hit_split,hit_split,show n+h+1=n+1+h by omega,
    show n-i+1=n+1-i by have := mem_range.mp hi;omega]

theorem loss_full (h₀ : hit Z 0 = 0)
    (he : 1 < bill C h (n+1) * hit Z (n+1+h)) :
    avg 3 (fun r => loss b h C (Z.part 3 r) n) ≤ loss b h C Z (n+1) := by
  unfold loss
  rw [avg_add,avg_const,extra_next,h₀,sub_zero,fee,mul_assoc]
  have hv := mul_le_mul_of_nonneg_left he.le (base_pos b (n+1)).le
  rw [base_next] at hv ⊢
  linarith [base_pos b n]

theorem loss_spare (hC : 1 ≤ C) {r : ℤ} (hr : r ∈ row 8) :
    avg 3 (fun x => (if x=r then 0 else base b n) + extra b h C (Z.part 3 x) n) ≤
      loss b h C Z (n+1) := by
  rw [avg_add,loss,extra_next]
  have hi := mul_nonneg (fee_pos hC b h (n+1))
    (sub_nonneg.mpr (hit_mono Z (Nat.zero_le (n+1+h))))
  have hb : (∑ x ∈ row 8, (if x=r then (0:ℝ) else base b n)) =
      8*base b n - if r ∈ row 8 then base b n else 0 := by
    have hc : ((row 8).card:ℝ)=8 := by
      exact_mod_cast (show ((row 8).card:ℤ)=8 from wt_row (by decide))
    simp_rw [show ∀ x : ℤ, (if x=r then 0 else base b n) =
      base b n - if x=r then base b n else 0 by intro x;split <;> simp]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc,sum_ite_eq']
  rw [avg,show (2:ℤ)^3=8 by decide,hb,base_next]
  rw [ite_eq_left hr];linarith

end

end Erdos195.Surf
