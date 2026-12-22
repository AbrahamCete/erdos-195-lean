import Erdos195.RippleMean

/-!
# Five-site rank test: quantitative obstruction

Only the laws on triples of sites are tested. In particular a hidden
four-coordinate correlation cannot on its own prevent monotonicity on
both four-term subprogressions.
-/

namespace Erdos195.Ripple
open Finset
open scoped BigOperators
noncomputable section

variable {α Ω Ξ : Type*} [LinearOrder α] [Fintype Ω] [Nonempty Ω]
  [Fintype Ξ] (L : Ω → α)

def Three (i j k : ℕ) : Prop :=
  i ≤ 4 ∧ j ≤ 4 ∧ k ≤ 4 ∧ i ≠ j ∧ j ≠ k ∧ k ≠ i

def Mixed (x : ℕ → Ξ → α) : Prop :=
  ∀ i j k, Three i j k → ∀ F : α → α → α → ℝ, (∀ a b c, |F a b c| ≤ 20) →
    |(𝔼 q, F (x i q) (x j q) (x k q)) - iid L F| ≤ 1/10000

private theorem abs_prod {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem abs_diff (a b : α) : |score L b - score L a| ≤ 2 := by
  linarith only [abs_sub (score L b) (score L a),score_bound L a,score_bound L b]

theorem H_bound (a b : α) : |H (score L) a b| ≤ 8 := by
  unfold H
  rw [sq]
  have h : |(2:ℝ)| ≤ 2 := by norm_num
  have t := abs_diff L a b
  apply le_trans (abs_sub _ _)
  linarith only [abs_prod (abs_prod h (sign_bound a b)) t,abs_prod t t]

theorem P_bound (a b c : α) : |P (score L) a b c| ≤ 20 := by
  unfold P
  apply le_trans (abs_sub _ _)
  rw [abs_neg]
  have h : |(2:ℝ)| ≤ 2 := by norm_num
  linarith only [H_bound L a b,abs_prod (abs_prod h (sign_bound a b)) (sign_bound b c)]

theorem X_bound (a b c : α) : |X (score L) a b c| ≤ 20 := by
  have h : |(2:ℝ)| ≤ 2 := by norm_num
  have t : |w (score L) a b| ≤ 3 := by
    unfold w
    apply le_trans (abs_sub _ _)
    linarith only [abs_diff L a b,sign_bound a b]
  unfold X
  linarith only [abs_prod (abs_prod h t) (score_bound L c)]

theorem Y_bound (a b c : α) : |Y (score L) a b c| ≤ 20 := by
  have h : |(2:ℝ)| ≤ 2 := by norm_num
  unfold Y
  linarith only [abs_prod (abs_prod h (sign_bound a b)) (score_bound L c)]

variable {L} {x : ℕ → Ξ → α}

theorem Mixed.small_J (h : Mixed L x) (i : ℕ) (hi : i ≤ 1) :
    𝔼 q, J (score L) (x i q) (x (i+1) q) (x (i+2) q) (x (i+3) q) ≤ 6/10000 := by
  have p := h i (i+1) (i+2) (by unfold Three; omega) _ (P_bound L)
  have q := h (i+3) (i+2) (i+1) (by unfold Three; omega) _ (P_bound L)
  have r := h i (i+1) (i+3) (by unfold Three; omega) _ (X_bound L)
  have t := h i (i+1) (i+2) (by unfold Three; omega) _ (X_bound L)
  have u := h (i+2) (i+3) (i+1) (by unfold Three; omega) _ (Y_bound L)
  have v := h (i+2) (i+3) i (by unfold Three; omega) _ (Y_bound L)
  simp only [mean_P,mean_X,mean_Y,sub_zero,abs_le] at p q r t u v
  simp only [J,expect_sub_distrib,expect_add_distrib]
  linarith only [p.2,q.2,r.2,t.1,u.1,v.2]

theorem Mixed.small_tie (h : Mixed L x) (i j k : ℕ) (t : Three i j k) :
    𝔼 q, tie (x i q) (x j q) ≤ collision L + 1/10000 := by
  have p := h i j k t (fun a b _ => tie a b)
    (fun a b _ => (tie_bound a b).trans (by norm_num))
  simp only [iid,Fintype.expect_const,abs_le] at p
  unfold collision
  linarith only [p.2]

theorem Mixed.large_H (h : Mixed L x) :
    2*variance L - 1/10000 ≤ 𝔼 q, H (score L) (x 0 q) (x 4 q) := by
  have p := h 0 4 2 (by unfold Three; omega) (fun a b _ => H (score L) a b)
    (fun a b _ => (H_bound L a b).trans (by norm_num))
  simp only [iid,Fintype.expect_const,mean_H,abs_le] at p
  linarith only [p.1]

variable [Nonempty Ξ]

/-- At least one of the ten three-site marginals is detectably biased. -/
theorem obstruction (t : collision L ≤ 1/4096)
    (f : ∀ q, Free (x 0 q) (x 1 q) (x 2 q) (x 3 q))
    (g : ∀ q, Free (x 1 q) (x 2 q) (x 3 q) (x 4 q)) :
    ¬ Mixed L x := by
  intro h
  have e := expect_le_expect (s := univ) (fun q _ => energy (score L)
    (x 0 q) (x 1 q) (x 2 q) (x 3 q) (x 4 q) (f q) (g q))
  simp only [errorCount,expect_add_distrib,Fintype.expect_const,← mul_expect] at e
  have a := h.small_J 0 (by decide)
  have b := h.small_J 1 (by decide)
  norm_num only [Nat.reduceAdd] at a b
  linarith only [e,a,b,h.large_H,t,variance_lower L,
    h.small_tie 0 1 2 (by unfold Three; omega),h.small_tie 1 2 3 (by unfold Three; omega),
    h.small_tie 2 3 4 (by unfold Three; omega),h.small_tie 3 4 0 (by unfold Three; omega)]

end
end Erdos195.Ripple
