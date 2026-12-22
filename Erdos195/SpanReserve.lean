import Erdos195.SpanSubview

/-! # A large total gain reserves a complete subrow -/

namespace Erdos195.Span
open Finset

variable {p : Clock} {m n d e a b t : ℤ}

private theorem exceptional {A : Bits} (s : A ⊆ row m) {f : ℤ → Prop}
    (h : ∀ x ∈ A, f x → ∀ y ∈ A, f y → x%d = y%d) :
    ∃ r, ∀ x ∈ A, f x → x ∈ cell m d r := by
  by_cases hh : ∃ x ∈ A, f x
  · obtain ⟨r,hr,hf⟩ := hh
    exact ⟨r,fun x hx he => mem_cell.mpr ⟨s hx,h x hx he r hr hf⟩⟩
  · push Not at hh
    exact ⟨0,fun x hx h => (hh _ hx h).elim⟩

/-- At most one class is contaminated at each end. -/
theorem Board.reserve (w : Board p m n) (hd : Mesh m d) (he : Dy e) (hm : m = d*e)
    (ha : 0 ≤ a) (hb : b ≤ n) (h : a < b) (t : ℤ) (hg : 2*e < gain p m a b t) :
    ∃ r, 0 ≤ r ∧ r < d ∧
      (∀ x ∈ cell m d r, x ∉ early p m (a+1) t) ∧
      (∀ x ∈ cell m d r, x ∈ early p m (b-1) t) := by
  let A := early p m b t \ early p m a t
  have hs : A ⊆ row m := sdiff_subset.trans (early_sub _ _ _ _)
  obtain ⟨u,hu⟩ := exceptional (f := Handoff p m a t d) hs
    (fun _ _ h₁ _ _ h₂ => w.exclusive hd ha (by omega) h₁ h₂)
  obtain ⟨v,hv⟩ := exceptional (f := Handoff p m (b-1) t d) hs
    (fun _ _ h₁ _ _ h₂ => w.exclusive hd (by omega) (by omega) h₁ h₂)
  have he' : ∃ x ∈ A, x ∉ cell m d u ∪ cell m d v := by
    by_contra! h'
    have hc := (wt_mono (show A ⊆ cell m d u ∪ cell m d v from fun x hx => h' x hx)).trans
      (wt_union _ _)
    rw [cell_wt hd.dy.pos he.pos.le hm,cell_wt hd.dy.pos he.pos.le hm] at hc
    exact not_le.mpr hg (by unfold gain;change wt A ≤ _;omega)
  obtain ⟨x,hx,hx'⟩ := he'
  have hr := mem_cell.mpr (show x ∈ row m ∧ x%d = x%d from ⟨hs hx,rfl⟩)
  refine ⟨x%d,Int.emod_nonneg _ hd.dy.pos.ne',Int.emod_lt_of_pos _ hd.dy.pos,?_⟩
  rw [cell_eq (m := m) (Int.emod_emod x d)]
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
  constructor
  · exact fun y hy h => hx' (mem_union_left _ (hu _ hx ⟨⟨_,hr,h₂⟩,_,hy,h⟩))
  · intro y hy
    by_contra hn
    exact hx' (mem_union_right _ (hv _ hx ⟨⟨_,hy,hn⟩,x,hr,by rwa [sub_add_cancel]⟩))

end Erdos195.Span
