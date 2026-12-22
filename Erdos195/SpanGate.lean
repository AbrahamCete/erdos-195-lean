import Erdos195.SpanBracket

/-! # Exact comparisons from the two flanking rows -/

namespace Erdos195.Span.Rapid
open Finset

variable (w : Rapid) {a b d l x y r z : ℤ}

private theorem motion (u : Tile b l d) (g : Visits a b l)
    (hr : r ∈ row w.m) (hz : z ∈ row w.m) (hne : r%d ≠ z%d)
    (he : r ∈ w.cut (w.axis a+24)) (ht : z ∉ w.cut (w.axis a-24))
    (h₁ : Close w.m w.n (w.axis a*w.m-32*w.m) x)
    (h₂ : Close w.m w.n (w.axis a*w.m-32*w.m) y)
    (hx : x ≤ (w.axis a+24)*w.m+r) (hy : (w.axis a-24)*w.m+z ≤ y)
    (hp : x%d = r%d) (hq : y%d = z%d) : w.p x < w.p y := by
  have hd := (w.mesh u).dv
  obtain ⟨hl,hu,_⟩ := w.around g (show w.Around a (w.axis a-24) by unfold Around; omega)
  obtain ⟨hl',hu',_⟩ := w.around g (show w.Around a (w.axis a+24) by unfold Around; omega)
  have hm := w.pos
  have hlr := mem_row.mp hr
  have hlz := mem_row.mp hz
  refine w.board.glide (w.clear_axis g.low g.high) le_rfl (by have := w.pos;omega)
    (w.mesh u) u.bound ?_ ?_ h₁ h₂ hx hy (by rwa [offset hd])
    (by rwa [offset hd]) (by rwa [offset hd,offset hd]) ?_
  · exact by_row hm hl' hu' hlr.1 hlr.2 (by rw [add_mul]; omega) (by rw [add_mul]; omega)
  · exact by_row hm hl hu hlz.1 hlz.2 (by rw [sub_mul]; omega) (by rw [sub_mul]; omega)
  · exact lt_of_lt_of_le (mem_early.mp he).2 ((mem_new hz).mp ht)

theorem before (u : Tile b l d) (g : Visits a b l)
    (hx : w.Zone a x) (hb : x%w.m ∈ w.mark (2048+b)) :
    w.p x < w.t ∧ ∀ y, w.Zone a y → w.In b l y → w.p x < w.p y := by
  have hp : w.Around a (w.axis a+24) := by unfold Around; omega
  have hn : w.Around a (w.axis a-24) := by unfold Around; omega
  obtain ⟨r,hr,he⟩ := w.old_witness u g hp hb
  obtain ⟨z,hz,ht⟩ := (w.live u g hn).2
  obtain ⟨q,hq,hq'⟩ := (w.live u g hp).1
  obtain ⟨hr',hr₁⟩ := mem_cell.mp hr
  have hz' := w.gap_sub _ _ hz
  have hq₁ := w.gap_sub _ _ hq
  have hf := (w.at_lane hz').mpr hz
  have hd := (w.mesh u).dv
  have hm := w.pos
  have hne : r%d ≠ z%d := by
    intro e
    exact (mem_sdiff.mp ((hf.iff_mod u).mpr (hr₁.symm.trans e) : w.In b l x)).2 hb
  have hr₂ := mem_row.mp hr'
  have hz₂ := mem_row.mp hz'
  have hq₂ := mem_row.mp hq₁
  have hxr : x ≤ (w.axis a+24)*w.m+r := by
    unfold Zone at hx; rw [add_mul]; omega
  constructor
  · obtain ⟨hl,hu,_⟩ := w.around g hp
    have hc := by_row (h := w.axis a*w.m-32*w.m) hm hl hu hq₂.1 hq₂.2
      (by rw [add_mul]; omega) (by rw [add_mul]; omega)
    refine lt_trans (w.motion u g hr' hz' hne he ht (hx.close g.low g.high) hc hxr (by rw [sub_mul,add_mul]; omega) hr₁.symm ?_) (mem_early.mp hq').2
    rw [offset hd]
    exact ((w.at_lane hq₁).mpr hq).same hf u
  · intro y hy hi
    apply w.motion u g hr' hz' hne he ht (hx.close g.low g.high) (hy.close g.low g.high) hxr _ hr₁.symm (hi.same hf u)
    unfold Zone at hy; rw [sub_mul]; omega

theorem after (u : Tile b l d) (g : Visits a b l)
    (hy : w.Zone a y) (hb : y%w.m ∉ w.mark (2048+b+l)) :
    w.t ≤ w.p y ∧ ∀ x, w.Zone a x → w.In b l x → w.p x < w.p y := by
  have hp : w.Around a (w.axis a+24) := by unfold Around; omega
  have hn : w.Around a (w.axis a-24) := by unfold Around; omega
  obtain ⟨z,hz,ht⟩ := w.new_witness u g hn hb
  obtain ⟨r,hr,he⟩ := (w.live u g hp).1
  obtain ⟨q,hq,hq'⟩ := (w.live u g hn).2
  obtain ⟨hz',hz₁⟩ := mem_cell.mp hz
  have hr' := w.gap_sub _ _ hr
  have hq₁ := w.gap_sub _ _ hq
  have hf := (w.at_lane hr').mpr hr
  have hd := (w.mesh u).dv
  have hm := w.pos
  have hne : r%d ≠ z%d := by
    intro e
    exact hb (mem_sdiff.mp ((hf.iff_mod u).mpr (hz₁.symm.trans e.symm) : w.In b l y)).1
  have hr₂ := mem_row.mp hr'
  have hz₂ := mem_row.mp hz'
  have hq₂ := mem_row.mp hq₁
  have hzy : (w.axis a-24)*w.m+z ≤ y := by
    unfold Zone at hy; rw [sub_mul]; omega
  constructor
  · obtain ⟨hl,hu,_⟩ := w.around g hn
    have hc := by_row (h := w.axis a*w.m-32*w.m) hm hl hu hq₂.1 hq₂.2
      (by rw [sub_mul]; omega) (by rw [sub_mul]; omega)
    apply le_trans ((mem_new hq₁).mp hq')
    refine (w.motion u g hr' hz' hne he ht hc (hy.close g.low g.high)
      (by rw [add_mul,sub_mul]; omega) hzy ?_ hz₁.symm).le
    rw [offset hd]
    exact ((w.at_lane hq₁).mpr hq).same hf u
  · intro x hx hi
    apply w.motion u g hr' hz' hne he ht (hx.close g.low g.high) (hy.close g.low g.high)
      _ hzy (hi.same hf u) hz₁.symm
    unfold Zone at hx; rw [add_mul]; omega

end Erdos195.Span.Rapid
