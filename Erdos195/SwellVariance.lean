import Erdos195.SwellCross
import Erdos195.ShoalReserve

/-! # A quadratic discount for missing comparison service

The change from a worst-cell to a subset bound is essential: a small
number of cells can now receive no service at all. The quadratic deficit
of each class is charged to a single common nonnegative majorant.
-/

namespace Erdos195.Swell
open Erdos195.Span Finset

noncomputable def surplus : ℝ := Q + 12800

noncomputable def factor : ℝ := Q + 8192

theorem standard : factor ≤ surplus := by norm_num [factor,surplus,Q]

noncomputable def credit (a : ℝ) := max (1-a) 0

theorem credit_nonneg (a : ℝ) : 0 ≤ credit a := le_max_right _ _

theorem factor_one : 1 < factor := by norm_num [factor,Q]

theorem factor_pos : 0 < factor := by linarith [factor_one]

theorem slots : ((row Q).card : ℝ) = Q := by
  have := wt_row (m := Q) (by decide)
  unfold wt at this
  exact_mod_cast this

variable {a w : ℝ} {f : ℤ → ℝ} {i : ℤ}

private theorem lower (ha : a ≤ 1) (hf : ∑ r ∈ row Q, f r ≤ Q*a) :
    Q*credit a ≤ ∑ r ∈ row Q, credit (f r) := by
  have h : (∑ r ∈ row Q, (1-f r)) ≤ ∑ r ∈ row Q, credit (f r) :=
    sum_le_sum fun r _ => le_max_left _ _
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,slots] at h
  rw [credit,max_eq_left (by linarith : 0 ≤ 1-a)]
  linarith

theorem variance (ha : a ≤ 1) (hf : ∑ r ∈ row Q, f r ≤ Q*a)
    (hi : i ∈ row Q) :
    Q*credit a^2 + (credit (f i)-credit a)^2 ≤ ∑ r ∈ row Q, credit (f r)^2 := by
  have hv := single_le_sum (s := row Q) (f := fun r => (credit (f r)-credit a)^2)
    (fun _ _ => sq_nonneg _) hi
  simp only [sub_sq,show ∀ x : ℝ, 2*x*credit a=x*(2*credit a) from fun x => by ring,
    sum_add_distrib,sum_sub_distrib,sum_const,←sum_mul,nsmul_eq_mul,slots] at hv
  have := mul_le_mul_of_nonneg_right (lower ha hf) (credit_nonneg a)
  linarith

theorem spread (ha : a ≤ 1) (hf : ∑ r ∈ row Q, f r ≤ Q*a) :
    Q*credit a^2 + ∑ r ∈ row Q, (credit (f r)-credit a)^2 ≤
      ∑ r ∈ row Q, credit (f r)^2 := by
  simp only [sub_sq,show ∀ x : ℝ, 2*x*credit a=x*(2*credit a) from fun x => by ring,
    sum_add_distrib,sum_sub_distrib,sum_const,←sum_mul,nsmul_eq_mul,slots]
  have := mul_le_mul_of_nonneg_right (lower ha hf) (credit_nonneg a)
  linarith

/-- A common envelope for the positive part of the saving at one cell. -/
private noncomputable def lag (c u : ℝ) := c*(c-u) + c^2/16384 + 4096*(u-c)^2

private theorem lag_nonneg (c u : ℝ) : 0 ≤ lag c u := by
  unfold lag
  nlinarith only [sq_nonneg (c-8192*(u-c))]

private theorem lag_covers (c u : ℝ) : c^2-u^2 ≤ lag c u := by
  unfold lag
  nlinarith only [sq_nonneg (c+8192*(u-c)),sq_nonneg (u-c)]

private theorem cheap (ha : a < 1) (hf : ∑ r ∈ row Q, f r ≤ Q*a)
    (hs : (∑ r ∈ row Q, (credit (f r)-credit a)^2) ≤ 12801*credit a^2) :
    (∑ r ∈ row Q, lag (credit a) (credit (f r))) ≤ 120000000*credit a^2 := by
  have hh := mul_le_mul_of_nonneg_left (lower ha.le hf) (credit_nonneg a)
  unfold lag
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,slots]
  norm_num [Q] at hh ⊢
  linarith only [hh,hs,sq_nonneg (credit a)]

/-- In a hypothetical fast traversal every subset has nearly its
expected minimum price. No individual minimum price is assumed. -/
theorem saving {F : Bits} (ha : a < 1) (hf : ∑ r ∈ row Q, f r ≤ Q*a)
    (hw : 0 < w) (hF : F ⊆ row Q)
    (high : 2^200 ≤ w*credit a^2)
    (hs : (∑ r ∈ row Q, w*credit (f r)^2) ≤ surplus*(w*credit a^2) + (Q:ℝ)*pad) :
    ((wt F:ℝ)-120000000)*(w*credit a^2) ≤ ∑ r ∈ F, w*credit (f r)^2 := by
  have hh : (Q:ℝ)*pad ≤ w*credit a^2 := by norm_num [Q,pad,rad] at *;linarith
  rw [←mul_sum] at hs
  have hv := mul_le_mul_of_nonneg_left (spread ha.le hf) hw.le
  unfold surplus at hs
  have ht : (∑ r ∈ row Q, (credit (f r)-credit a)^2) ≤ 12801*credit a^2 := by
    apply le_of_mul_le_mul_left _ hw
    linarith only [hv,hs,hh]
  have hq : (∑ r ∈ F, (credit a^2-credit (f r)^2)) ≤ 120000000*credit a^2 :=
    le_trans (sum_le_sum (fun r _ => lag_covers _ _))
      ((sum_le_sum_of_subset_of_nonneg hF (fun r _ _ => lag_nonneg _ _)).trans (cheap ha hf ht))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hq
  rw [←mul_sum,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hw.le
  simp only [wt,Int.cast_natCast]
  linarith only [hq]

end Erdos195.Swell
