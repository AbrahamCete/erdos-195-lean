import Erdos195.TackPass
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Charging lane gains to disjoint handoff times

A gain at width de uses at least P transitions per lane if a complete
passage at width e costs P. At each transition at most e lanes can be
charged. Two boundary classes are allowed to enter for free.
-/

namespace Erdos195.Tack
open Erdos195.Span Finset

noncomputable def tick (p : Clock) (m t d k x : ℤ) : ℤ := by
  classical
  exact if Handoff p m k t d x then 1 else 0

variable {p : Clock} {m n d e P a b t x k : ℤ}

private theorem tick_nonneg (p : Clock) (m t d k x : ℤ) : 0 ≤ tick p m t d k x := by
  unfold tick; split <;> decide

theorem toll (w : Board p m n) (hd : Mesh m d) (he : Dy e) (hm : m = d*e)
    (hk : 0 ≤ k) (hk' : k < n) (t : ℤ) {A : Bits} (hA : A ⊆ row m) :
    ∑ x ∈ A, tick p m t d k x ≤ e := by
  classical
  let F := A.filter (Handoff p m k t d)
  have hc : ∑ x ∈ A, tick p m t d k x = wt F := by
    unfold tick
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hc]
  by_cases hh : 0 < wt F
  · obtain ⟨z,hz⟩ := wt_exists hh
    have hu : F ⊆ cell m d z := by
      intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_cell.mpr ⟨hA hx,w.exclusive hd hk hk' h (mem_filter.mp hz).2⟩
    exact (wt_mono hu).trans (cell_wt hd.dy.pos he.pos.le hm z).le
  exact (le_of_not_gt hh).trans he.pos.le

private theorem Pass.lane (h : Pass e P) (hP : 0 < P) (w : Board p m n) (hd : Mesh m d)
    (he : Dy e) (hm : m = d*e) (ha : 0 ≤ a) (hb : b ≤ n) (hab : a < b)
    (hx : x ∈ early p m b t \ early p m a t) :
    P ≤ (∑ k ∈ Ico a b, tick p m t d k x) +
      (tick p m t d a x + tick p m t d (b-1) x)*P := by
  have hn := sum_nonneg (s := Ico a b) (fun k _ => tick_nonneg p m t d k x)
  have hl := tick_nonneg p m t d a x
  have hr := tick_nonneg p m t d (b-1) x
  by_cases hu : 1 ≤ tick p m t d a x + tick p m t d (b-1) x
  · have := mul_le_mul_of_nonneg_right hu hP.le
    rw [one_mul] at this
    omega
  have h₁ : ¬ Handoff p m a t d x := by
    intro ht
    have : tick p m t d a x = 1 := ite_eq_left ht
    omega
  have h₂ : ¬ Handoff p m (b-1) t d x := by
    intro ht
    have : tick p m t d (b-1) x = 1 := ite_eq_left ht
    omega
  obtain ⟨i,j,hi,hij,hj,hp,hk⟩ := h.segment w hd he hm ha hb hab hx h₁ h₂
  have hq : (∑ k ∈ Ico i j, tick p m t d k x) = j-i := by
    refine Eq.trans (sum_congr rfl (g := fun _ => (1:ℤ)) ?_) ?_
    · intro k h'
      obtain ⟨hl,hu⟩ := mem_Ico.mp h'
      exact ite_eq_left (hk k hl hu)
    rw [sum_const,nsmul_eq_mul,mul_one,Int.card_Ico,Int.toNat_of_nonneg (sub_nonneg.mpr hij.le)]
  have hs : (∑ k ∈ Ico i j, tick p m t d k x) ≤ ∑ k ∈ Ico a b, tick p m t d k x :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hi hj) (fun k _ _ => tick_nonneg p m t d k x)
  exact (hp.trans (hq.ge.trans hs)).trans
    (le_add_of_nonneg_right (mul_nonneg (add_nonneg hl hr) hP.le))

/-- No assumption of monotone row growth: one may charge the entire
one-sided difference at an arbitrary threshold. -/
theorem Pass.count (h : Pass e P) (hP : 0 < P) (w : Board p m n) (hd : Mesh m d)
    (he : Dy e) (hm : m = d*e) (ha : 0 ≤ a) (hb : b ≤ n) (hab : a ≤ b) (t : ℤ) :
    gain p m a b t * P ≤ (b-a)*e + (e+e)*P := by
  rcases hab.eq_or_lt with rfl | hab
  · simpa [gain] using mul_nonneg (add_nonneg he.pos.le he.pos.le) hP.le
  let A := early p m b t \ early p m a t
  have hA : A ⊆ row m := fun _ hx => early_sub _ _ _ _ (mem_sdiff.mp hx).1
  have hu (k : ℤ) (hk : k ∈ Ico a b) : ∑ x ∈ A, tick p m t d k x ≤ e := by
    obtain ⟨hl,hh⟩ := mem_Ico.mp hk
    exact toll w hd he hm (by omega) (by omega) t hA
  have hi := sum_le_sum hu
  rw [sum_const,nsmul_eq_mul,Int.card_Ico,Int.toNat_of_nonneg (sub_nonneg.mpr hab.le)] at hi
  have ho := mul_le_mul_of_nonneg_right
    (add_le_add (hu a (mem_Ico.mpr ⟨le_rfl,hab⟩))
      (hu (b-1) (mem_Ico.mpr ⟨by omega,by omega⟩))) hP.le
  have hc := sum_le_sum (s := A) (fun _ hx => h.lane hP w hd he hm ha hb hab hx)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_mul,sum_add_distrib,sum_comm] at hc
  exact hc.trans (add_le_add hi ho)

end Erdos195.Tack
