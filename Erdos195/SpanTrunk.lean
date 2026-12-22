import Erdos195.SpanReserve

/-! # On the last-empty / first-full segment no other class gains -/

namespace Erdos195.Span
open Finset

private theorem discrete {P : ℤ → Prop} {a b : ℤ} (h : a ≤ b) (ha : ¬P a) (hb : P b) :
    ∃ i, a ≤ i ∧ i < b ∧ ¬P i ∧ P (i+1) := by
  classical
  let A := (Icc a b).filter P
  have he : b ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨h,le_rfl⟩,hb⟩
  obtain ⟨i,hi,hmin⟩ := A.exists_min_image id ⟨_,he⟩
  obtain ⟨hl,hh⟩ := mem_filter.mp hi
  rw [mem_Icc] at hl
  have hh' : i ≠ a := by rintro rfl; contradiction
  refine ⟨i-1,by omega,by omega,?_,by rwa [sub_add_cancel]⟩
  intro hn
  have : i ≤ i-1 := hmin _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hn⟩)
  omega

variable {p : Clock} {m n d e a b t r : ℤ}

/-- A complete gain of one whole class, realized without any gain outside it. -/
theorem passage (hd : Mesh m d) (he : Dy e) (hm : m = d*e) (h : a ≤ b)
    (h₁ : ∀ x ∈ cell m d r, x ∉ early p m a t)
    (h₂ : ∀ x ∈ cell m d r, x ∈ early p m b t) :
    ∃ i j, a ≤ i ∧ i < j ∧ j ≤ b ∧ (∀ k, i ≤ k → k < j → Handoff p m k t d r) ∧
      (∀ x ∈ cell m d r, x ∉ early p m i t) ∧ (∀ x ∈ cell m d r, x ∈ early p m j t) := by
  classical
  let C := cell m d r
  let full (k : ℤ) := C ⊆ early p m k t
  let void (k : ℤ) := ∀ x ∈ C, x ∉ early p m k t
  have hc : wt C = e := cell_wt hd.dy.pos he.pos.le hm r
  obtain ⟨z,hz⟩ := wt_exists (hc.symm ▸ he.pos : 0 < wt C)
  let A := (Icc a b).filter full
  have hA : b ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨h,le_rfl⟩,fun x hx => h₂ x hx⟩
  obtain ⟨j,hj,hfirst⟩ := A.exists_min_image id ⟨_,hA⟩
  obtain ⟨hx,hf⟩ := mem_filter.mp hj
  obtain ⟨haj,hjb⟩ := mem_Icc.mp hx
  let B := (Icc a j).filter void
  obtain ⟨i,hi,hlast⟩ := B.exists_max_image id
    ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,haj⟩,h₁⟩⟩
  obtain ⟨hy,hv⟩ := mem_filter.mp hi
  obtain ⟨hai,hij⟩ := mem_Icc.mp hy
  have hij' : i < j := lt_of_le_of_ne hij (by rintro rfl; exact hv z hz (hf hz))
  have hall : ∀ k, i ≤ k → k < j → Handoff p m k t d r := by
    intro k hik hkj
    have hu : ¬full k := by
      intro hk
      have : j ≤ k := hfirst _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hk⟩)
      omega
    have ht : ¬void (k+1) := by
      intro hk
      have : k+1 ≤ i := hlast _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hk⟩)
      omega
    unfold void at ht
    push Not at ht
    have hw : Handoff p m k t d r := by
      refine ⟨?_,ht⟩
      by_contra! h'
      exact hu (fun x hx => h' _ hx)
    exact hw
  exact ⟨i,j,hai,hij',hjb,hall,hv,fun _ h => hf h⟩

/-- A complete gain of one whole class, with total gain at most its width. -/
theorem Board.trunk (w : Board p m n) (hd : Mesh m d) (he : Dy e) (hm : m = d*e)
    (ha : 0 ≤ a) (hb : b ≤ n) (h : a ≤ b)
    (h₁ : ∀ x ∈ cell m d r, x ∉ early p m a t)
    (h₂ : ∀ x ∈ cell m d r, x ∈ early p m b t) :
    ∃ i j, a ≤ i ∧ i < j ∧ j ≤ b ∧ gain p m i j t ≤ e ∧
      (∀ x ∈ cell m d r, x ∉ early p m i t) ∧ (∀ x ∈ cell m d r, x ∈ early p m j t) := by
  obtain ⟨i,j,hai,hij,hjb,hall,hv,hf⟩ := passage hd he hm h h₁ h₂
  let C := cell m d r
  have hc : wt C = e := cell_wt hd.dy.pos he.pos.le hm r
  have hs : early p m j t \ early p m i t ⊆ C := by
    intro x hx'
    obtain ⟨h₃,h₄⟩ := mem_sdiff.mp hx'
    obtain ⟨k,hik,hkj,hs,hs'⟩ := discrete (P := fun u => x ∈ early p m u t) hij.le h₄ h₃
    have hw := hall k hik hkj
    exact mem_cell.mpr ⟨early_sub _ _ _ _ h₃,w.exclusive hd (by omega) (by omega)
      (change_handoff (mem_sdiff.mpr ⟨hs',hs⟩) d) hw⟩
  exact ⟨i,j,hai,hij,hjb,(wt_mono hs).trans hc.le,hv,hf⟩

end Erdos195.Span
