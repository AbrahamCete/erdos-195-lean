import Erdos195.SwellSprint
import Erdos195.SwellVariance

/-! # Improving the required time by a factor strictly larger than Q -/

namespace Erdos195.Swell
open Erdos195.Span Finset

abbrev start : ℤ := 2^256

/-- All the crossing costs used below refer to the same strip width. -/
def Charge (p : Clock) (m : ℤ) (w : ℝ) (f : ℤ → ℝ) :=
  ∀ r ∈ row Q, ∀ i j t, 0 ≤ i → i ≤ j → Swap p m t i j r →
    w*credit (f r)^2 ≤ (j:ℝ)-i

variable {p : Clock} {n t l m : ℤ} {w a : ℝ} {f : ℤ → ℝ}

theorem Charge.receipt {F : Bits} {i j : ℤ} (h : Charge p m w f) (g : Clear p m)
    (hm : m = Q*l) (hi : 0 ≤ i) (hj : i ≤ j) (hf : F ⊆ row Q)
    (hs : ∀ r ∈ F, Swap p m t i j r) :
    (∑ r ∈ F, w*credit (f r)^2) ≤ (j:ℝ)-i+Q*pad := by
  obtain ⟨u,v,hv,hb⟩ := g.bill hm hi hj hf hs
  have ht : (∑ r ∈ F, ((v r:ℝ)-u r-pad)) ≤ (j:ℝ)-i := by exact_mod_cast hb
  rw [sum_sub_distrib _ (fun _ => (pad:ℝ)),sum_const,nsmul_eq_mul] at ht
  have hc : (F.card:ℝ) ≤ Q := by
    rw [←slots]
    exact_mod_cast card_le_card hf
  have hw := mul_le_mul_of_nonneg_right hc (by norm_num [pad,rad] : (0:ℝ) ≤ pad)
  apply le_trans _ (show (∑ r ∈ F, ((v r:ℝ)-u r)) ≤ (j:ℝ)-i+Q*pad by linarith)
  apply sum_le_sum
  intro r hr
  obtain ⟨h₁,h₂,_,hw⟩ := hv _ hr
  exact h _ (hf hr) _ _ _ (hi.trans h₁) h₂ hw

theorem Charge.total (h : Charge p m w f) (g : Clear p m) (hm : m = Q*l)
    (hn : 0 ≤ n) (ho : Off p m 0 t) (he : On p m n t) :
    (∑ r ∈ row Q, w*credit (f r)^2) ≤ (n:ℝ)+Q*pad := by
  have hh (r : ℤ) (_ : r ∈ row Q) : Swap p m t 0 n r := by
    unfold Swap
    rw [ho,he]
    exact ⟨fun _ _ => notMem_empty _,cell_sub _ _ _⟩
  simpa only [Int.cast_zero,sub_zero] using h.receipt g hm le_rfl hn (Subset.rfl : row Q ⊆ row Q) hh

private theorem round {x : ℝ} (hn : start ≤ n) (ht : (n:ℝ) < surplus*x) :
    2^200 ≤ x ∧ ∃ L : ℤ, rad+32 ≤ L ∧ n ≤ (Q+262144)*L ∧
      (L:ℝ) ≤ x ∧ (Q:ℝ)*pad ≤ L := by
  have hb : (2:ℝ)^256 ≤ n := by exact_mod_cast hn
  let L : ℤ := ⌊x⌋
  have hu : x < (L:ℝ)+1 := Int.lt_floor_add_one _
  norm_num [surplus,Q] at ht
  have hh : (2:ℝ)^200 ≤ x := by linarith
  refine ⟨hh,L,?_,?_,Int.floor_le _,?_⟩
  · have he : (rad:ℝ)+32 ≤ L := by norm_num [rad];linarith
    exact_mod_cast he
  · have he : (n:ℝ) ≤ ((Q:ℝ)+262144)*L := by norm_num [Q];linarith
    exact_mod_cast he
  · norm_num [Q,rad,pad];linarith

theorem Charge.rate {L : ℤ} (h : Charge p m w f) (hw : 0 < w) (ha : a < 1)
    (hf : ∑ r ∈ row Q, f r ≤ Q*a) (hs : Clear p m) (hm : m = Q*l) (hl : 0 < l)
    (hp : 0 < L) (hh : 2^200 ≤ w*credit a^2) (hu : (L:ℝ) ≤ w*credit a^2)
    (hv : (Q:ℝ)*pad ≤ L)
    (ht : (∑ r ∈ row Q, w*credit (f r)^2) ≤ surplus*(w*credit a^2) + (Q:ℝ)*pad) :
    Rate p m l L := by
  intro i j u hi hj h₁ h₂
  obtain ⟨F,hF,hc,he⟩ := cells hm hl h₁ h₂ (early_sub _ _ _ _)
  have he' : (wt F-120000000)*L ≤ j-i+L := by
    by_cases hsize : 120000000 ≤ wt F
    · have hq := (saving ha hf hw hF hh ht).trans (h.receipt hs hm hi hj hF hc)
      have := (mul_le_mul_of_nonneg_left hu
        (by exact_mod_cast (sub_nonneg.mpr hsize) : 0 ≤ (wt F:ℝ)-120000000)).trans
          (hq.trans (add_le_add_right hv _))
      exact_mod_cast this
    exact (mul_nonpos_of_nonpos_of_nonneg (by omega) hp.le).trans (by omega)
  refine (mul_le_mul_of_nonneg_right he hp.le).trans ?_
  rw [mul_right_comm,add_mul]
  rw [sub_mul] at he'
  exact mul_le_mul_of_nonneg_right (by omega) hl.le

theorem Charge.bonus (h : Charge p m w f) (hw : 0 < w) (ha : a < 1)
    (hf : ∑ r ∈ row Q, f r ≤ Q*a) (hs : Sweep p m)
    (g : Arch p m n (Regular p m)) (hm : m = Q*l) (hl : 0 < l)
    (hn : start ≤ n) (ho : Off p m 0 t) (he : On p m n t) :
    surplus*(w*credit a^2) ≤ n := by
  by_contra! h'
  obtain ⟨hh,L,hL,hL',hu,hv⟩ := round hn h'
  have ht := (h.total hs.clear hm g.len ho he).trans (add_le_add_left h'.le _)
  have hc : Rate p m l L := by
    intro i j u
    exact h.rate hw ha hf hs.clear hm hl (by unfold rad at *;omega) hh hu hv ht
      (i := i) (k := j) (u := u)
  exact Race.impossible ⟨g,hs,hm,hl,hL,ho,he,hc,hL'⟩

theorem Charge.improve (h : Charge p m w f) (hw : 0 < w) (ha : a < 1)
    (hf : ∑ r ∈ row Q, f r ≤ Q*a) (hs : Sweep p m)
    (g : Arch p m n (Regular p m)) (hm : m = Q*l) (hl : 0 < l)
    (hn : start ≤ n) (ho : Off p m 0 t) (he : On p m n t) :
    factor*(w*credit a^2) ≤ n :=
  (mul_le_mul_of_nonneg_right standard (mul_nonneg hw.le (sq_nonneg _))).trans
    (h.bonus hw ha hf hs g hm hl hn ho he)

end Erdos195.Swell
