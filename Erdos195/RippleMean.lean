import Erdos195.RippleEnergy

/-!
# Five-site rank test: exact independent means

Use the empirical law of the actual coarse ranks, not an idealized
continuous distribution. No equal-size assumption on bins is needed.
-/

namespace Erdos195.Ripple
open Finset
open scoped BigOperators
noncomputable section

variable {α Ω : Type*} [LinearOrder α] [Fintype Ω] (L : Ω → α)

def score (a : α) : ℝ := 𝔼 i, s (L i) a
def collision : ℝ := 𝔼 i, 𝔼 j, tie (L i) (L j)
def variance : ℝ := 𝔼 i, (score L (L i))^2
def iid (F : α → α → α → ℝ) : ℝ := 𝔼 i, 𝔼 j, 𝔼 k, F (L i) (L j) (L k)

theorem score_flip (a : α) : 𝔼 i, s a (L i) = -score L a := by
  simp only [score, ← expect_neg_distrib]
  exact expect_congr rfl fun i _ => flip (L i) a

theorem centered : 𝔼 i, score L (L i) = 0 := by
  have E := expect_comm univ univ (fun i j => s (L j) (L i))
  change (𝔼 i, score L (L i)) = _ at E
  simp only [score_flip,expect_neg_distrib] at E
  linarith

theorem triple_mean :
    iid L (fun a b c => s a b * s b c) = -variance L := by
  unfold iid
  rw [expect_comm]
  simp only [← mul_expect, ← expect_mul, score_flip]
  simp only [score, mul_neg, ← sq, expect_neg_distrib, variance]

omit [LinearOrder α] in
theorem rotate (F : α → α → α → ℝ) :
    iid L (fun a b c => F b c a) = iid L F := by
  unfold iid
  rw [expect_comm]
  exact expect_congr rfl fun i _ => expect_comm _ _ _

variable [Nonempty Ω]

theorem variance_lower : 1 - collision L ≤ 3 * variance L := by
  have h := expect_le_expect (s := univ) (fun i _ =>
    expect_le_expect (s := univ) (fun j _ =>
      expect_le_expect (s := univ) (fun k _ => cycle (L i) (L j) (L k))))
  simp only [expect_add_distrib,expect_sub_distrib,expect_neg_distrib,Fintype.expect_const] at h
  let G := fun a b c : α => s a b * s b c
  change 1 - collision L ≤ -(iid L G + iid L (fun a b c => G b c a) +
    iid L (fun a b c => G c a b)) at h
  rw [rotate L G,rotate L (fun a b c => G b c a),rotate L G] at h
  unfold G at h
  rw [triple_mean] at h
  linarith

theorem mean_H : (𝔼 i, 𝔼 j, H (score L) (L i) (L j)) = 2*variance L := by
  let U := fun i => score L (L i)
  have E : (𝔼 i, 𝔼 j, s (L i) (L j)*U j) = variance L := by
    rw [expect_comm]
    simp only [← expect_mul, score, U, ← sq, variance]
  have F : (𝔼 i, 𝔼 j, s (L i) (L j)*U i) = -variance L := by
    simp only [← expect_mul, score_flip, U, neg_mul, ← sq, expect_neg_distrib, variance]
  have h (i j : Ω) : H (score L) (L i) (L j) =
      2*(s (L i) (L j)*U j) - 2*(s (L i) (L j)*U i) -
      ((U j)^2 + (U i)^2 - 2*(U i*U j)) := by unfold H U; ring
  simp only [h,expect_sub_distrib,expect_add_distrib,Fintype.expect_const,
    ← mul_expect,E,F,show (𝔼 i, U i) = 0 from centered L,mul_zero]
  unfold variance U
  ring

theorem mean_P : iid L (P (score L)) = 0 := by
  have t := triple_mean L
  unfold iid at t ⊢
  simp only [← mul_expect] at t
  simp only [P,mul_assoc,expect_sub_distrib,expect_neg_distrib,Fintype.expect_const,
    ← mul_expect,mean_H,t]
  ring

omit [Nonempty Ω] in
theorem mean_X : iid L (X (score L)) = 0 := by
  simp only [iid,X,← mul_expect,centered,mul_zero,expect_const_zero]

omit [Nonempty Ω] in
theorem mean_Y : iid L (Y (score L)) = 0 := by
  simp only [iid,Y,← mul_expect,centered,mul_zero,expect_const_zero]

theorem score_bound (a : α) : |score L a| ≤ 1 :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ => sign_bound (L i) a)

end
end Erdos195.Ripple
