import Erdos195.SpanTile

/-! # A partial class on both flanks of a row -/

namespace Erdos195.Span.Rapid
open Finset

variable (w : Rapid) {a b d l i k x : ℤ}

def Around (a i : ℤ) := w.axis a - 24 ≤ i ∧ i ≤ w.axis a + 24

theorem around (g : Visits a b l) (h : w.Around a i) :
    0 ≤ i ∧ i ≤ w.n ∧
    4*((2048+a)*w.s - wt (w.cut i)) < w.s ∧
    4*(wt (w.cut i) - (2048+a)*w.s) < w.s :=
  w.sample _ _ g.low g.high h.1 h.2

theorem bracket (u : Tile b l d) (g : Visits a b l) (h : w.Around a i) :
    4 * wt (w.mark (2048+b) \ w.cut i) < w.s ∧
    4 * wt (w.cut i \ w.mark (2048+b+l)) < w.s ∧
    3*w.s ≤ 4 * (wt (w.cut i) - wt (w.mark (2048+b))) ∧
    3*w.s ≤ 4 * (wt (w.mark (2048+b+l)) - wt (w.cut i)) := by
  obtain ⟨hl,hh,h₁,h₂⟩ := w.around g h
  have := u.low
  have := u.high
  have := g.starts
  have := g.ends
  have hs := w.large
  have ht := mul_le_mul_of_nonneg_right (show 2048+b+1 ≤ 2048+a by omega) hs.le
  have hw := mul_le_mul_of_nonneg_right (show 2048+a+1 ≤ 2048+b+l by omega) hs.le
  rw [add_mul,one_mul] at ht hw
  have hx := w.mark_wt (b := 2048+b) (by omega) (by omega)
  have hy := w.mark_wt (b := 2048+b+l) (by omega) (by omega)
  have hi := w.near_cut hl hh (w.clear a i g.low g.high h.1 h.2)
  exact ⟨w.contain (w.near_mark (by omega) (by omega)) hi (by omega),
    w.contain hi (w.near_mark (by omega) (by omega)) (by omega),by omega,by omega⟩

theorem live (u : Tile b l d) (g : Visits a b l) (h : w.Around a i) :
    (∃ x ∈ w.gap b l, x ∈ w.cut i) ∧ (∃ x ∈ w.gap b l, x ∉ w.cut i) := by
  obtain ⟨hl,hu,hi,hj⟩ := w.bracket u g h
  have := w.large
  constructor
  · by_contra! hn
    have hg : w.cut i \ w.mark (2048+b) ⊆ w.cut i \ w.mark (2048+b+l) := by
      intro x hx
      obtain ⟨hx',hy⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hx',fun h' => hn x (mem_sdiff.mpr ⟨h',hy⟩) hx'⟩
    have := wt_mono hg
    have := wt_inc (w.mark (2048+b)) (w.cut i)
    omega
  · by_contra! hn
    have hg : w.mark (2048+b+l) \ w.cut i ⊆ w.mark (2048+b) \ w.cut i := by
      intro x hx
      obtain ⟨hx',hy⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨by by_contra h'; exact hy (hn x (mem_sdiff.mpr ⟨hx',h'⟩)),hy⟩
    have := wt_mono hg
    have := wt_inc (w.cut i) (w.mark (2048+b+l))
    omega

theorem wide (u : Tile b l d) (x : ℤ) : w.s ≤ wt (cell w.m d x) := by
  rw [cell_wt u.dy.pos (mul_nonneg u.pos.le w.large.le)
    (show w.m = d*(l*w.s) by rw [← mul_assoc,u.size,w.width])]
  exact le_mul_of_one_le_left w.large.le u.pos

theorem old_witness (u : Tile b l d) (g : Visits a b l) (h : w.Around a i)
    (hx : x%w.m ∈ w.mark (2048+b)) : ∃ r ∈ cell w.m d x, r ∈ w.cut i := by
  apply wt_find
  have ht : cell w.m d x \ w.cut i ⊆ w.mark (2048+b) \ w.cut i := by
    intro z hz
    obtain ⟨hz',hy⟩ := mem_sdiff.mp hz
    rw [← cell_eq (m := w.m) (Int.emod_emod_of_dvd x (w.mesh u).dv)] at hz'
    exact mem_sdiff.mpr ⟨w.lower u _ hx hz',hy⟩
  have := wt_mono ht
  have := (w.bracket u g h).1
  have := w.wide u x
  have := w.large
  omega

theorem new_witness (u : Tile b l d) (g : Visits a b l) (h : w.Around a i)
    (hx : x%w.m ∉ w.mark (2048+b+l)) : ∃ r ∈ cell w.m d x, r ∉ w.cut i := by
  by_contra! hn
  have ht : cell w.m d x ⊆ w.cut i \ w.mark (2048+b+l) := by
    intro z hz
    obtain ⟨hr,he⟩ := mem_cell.mp hz
    have hm : x%w.m ∈ row w.m := mem_row.mpr
      ⟨Int.emod_nonneg _ w.pos.ne',Int.emod_lt_of_pos _ w.pos⟩
    exact mem_sdiff.mpr ⟨hn _ hz,fun h' => hx (w.upper u _ h'
      (mem_cell.mpr ⟨hm,by rw [Int.emod_emod_of_dvd _ (w.mesh u).dv,he]⟩))⟩
  have := wt_mono ht
  have := (w.bracket u g h).2.1
  have := w.wide u x
  have := w.large
  omega

end Erdos195.Span.Rapid
