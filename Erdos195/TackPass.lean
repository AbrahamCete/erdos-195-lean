import Erdos195.TackPace
import Erdos195.SpanTrunk
import Erdos195.SpanSubview

/-! # A lane class pays for its own crossing -/

namespace Erdos195.Tack
open Erdos195.Span Finset

/-- A lower bound on the length of a complete passage, including all
thresholds and all clocks giving a valid board of the specified width. -/
def Pass (e P : ℤ) := ∀ {p : Clock} {n t : ℤ}, Board p e n →
  wt (early p e 0 t) = 0 → wt (early p e n t) = e → P ≤ n

variable {p : Clock} {m n d e P a b t x : ℤ}

theorem Pass.length (h : Pass e P) (w : Board p m n) (hd : Mesh m d)
    (he : Dy e) (hm : m = d*e) (ha : 0 ≤ a) (hb : b ≤ n) (hab : a ≤ b)
    (h₁ : ∀ u ∈ cell m d x, u ∉ early p m a t)
    (h₂ : ∀ u ∈ cell m d x, u ∈ early p m b t) : P ≤ b-a := by
  let r := x%d
  have v : View m n e (b-a) d r a :=
    ⟨hd.dy,he,hm,Int.emod_nonneg _ hd.dy.pos.ne',Int.emod_lt_of_pos _ hd.dy.pos,
      ha,sub_nonneg.mpr hab,by omega⟩
  have H (u : ℤ) (hu : u ∈ row e) : d*u+r ∈ cell m d x := by
    rw [← cell_eq (a := r) (Int.emod_emod x d)]
    exact cell_map hd.dy.pos v.low v.high hm hu
  apply h (t := t) (v.board w)
  · suffices early (Span.zoom p m d r a) e 0 t = ∅ by rw [this,wt_empty]
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro u hu
    obtain ⟨hu,hz⟩ := mem_early.mp hu
    rw [zoom_eq p hm,add_zero] at hz
    exact h₁ _ (H u hu) (mem_early.mpr ⟨cell_sub _ _ _ (H u hu),hz⟩)
  · suffices early (Span.zoom p m d r a) e (b-a) t = row e by rw [this,wt_row he.pos.le]
    refine Subset.antisymm (early_sub _ _ _ _) ?_
    intro u hu
    apply mem_early.mpr
    refine ⟨hu,?_⟩
    rw [zoom_eq p hm,add_sub_cancel]
    exact (mem_early.mp (h₂ _ (H u hu))).2

/-- Except for the two boundary handoffs, a newly acquired lane
carries an entire uninterrupted segment of handoffs of its class. -/
theorem Pass.segment (h : Pass e P) (w : Board p m n) (hd : Mesh m d)
    (he : Dy e) (hm : m = d*e) (ha : 0 ≤ a) (hb : b ≤ n) (hab : a < b)
    (hx : x ∈ early p m b t \ early p m a t)
    (hl : ¬ Handoff p m a t d x) (hr : ¬ Handoff p m (b-1) t d x) :
    ∃ i j, a ≤ i ∧ i < j ∧ j ≤ b ∧ P ≤ j-i ∧
      ∀ k, i ≤ k → k < j → Handoff p m k t d x := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
  have hc : x ∈ cell m d x := mem_cell.mpr ⟨early_sub _ _ _ _ h₁,rfl⟩
  have hf (u : ℤ) (hu : u ∈ cell m d x) : u ∉ early p m (a+1) t :=
    fun hu' => hl ⟨⟨x,hc,h₂⟩,u,hu,hu'⟩
  have hg (u : ℤ) (hu : u ∈ cell m d x) : u ∈ early p m (b-1) t := by
    by_contra hu'
    exact hr ⟨⟨u,hu,hu'⟩,x,hc,by rwa [sub_add_cancel]⟩
  have hh : a+1 ≠ b := by rintro rfl; exact hf _ hc h₁
  obtain ⟨i,j,hi,hij,hj,hk,hl,hr⟩ := passage hd he hm (by omega : a+1 ≤ b-1) hf hg
  exact ⟨i,j,by omega,hij,by omega,h.length w hd he hm (by omega) (by omega) hij.le hl hr,hk⟩

end Erdos195.Tack
