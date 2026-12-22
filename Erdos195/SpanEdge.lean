import Erdos195.SpanGate

/-! # The first late and last early entry locate a spatial digit -/

namespace Erdos195.Span.Rapid
open Finset

variable (w : Rapid) {a b d l x i r : ℤ}

private theorem to_point (h : r ∈ row w.m) (hg : r ∈ w.gap b l) (a : ℤ) :
    w.Zone a (w.axis a*w.m+r) ∧ w.In b l (w.axis a*w.m+r) := by
  refine ⟨point_zone (w.point_of_lane a h),?_⟩
  have hh := (w.at_lane h).mpr hg
  unfold In; rw [offset (dvd_refl _)]
  exact hh

theorem floor_exists (u : Tile b l d) (g : Visits a b l) : ∃ x, w.Floor a x := by
  obtain ⟨r,hr,h⟩ := (w.live u g (show w.Around a (w.axis a) by unfold Around; omega)).2
  let A := row w.m \ w.cut (w.axis a)
  have he : r ∈ A := mem_sdiff.mpr ⟨w.gap_sub _ _ hr,h⟩
  obtain ⟨x,hx,hmin⟩ := A.exists_min_image (fun z => w.p (w.axis a*w.m+z)) ⟨_,he⟩
  obtain ⟨hs,ht⟩ := mem_sdiff.mp hx
  refine ⟨_,w.point_of_lane a hs,(mem_new hs).mp ht,?_⟩
  intro y hy hy'
  obtain ⟨q,hq,rfl⟩ := hy.lane
  exact hmin q (mem_sdiff.mpr ⟨hq,(mem_new hq).mpr hy'⟩)

theorem roof_exists (u : Tile b l d) (g : Visits a b l) : ∃ x, w.Roof a x := by
  obtain ⟨r,_,h⟩ := (w.live u g (show w.Around a (w.axis a) by unfold Around; omega)).1
  obtain ⟨x,hx,hmax⟩ := (w.cut (w.axis a)).exists_max_image
    (fun z => w.p (w.axis a*w.m+z)) ⟨_,h⟩
  obtain ⟨hs,ht⟩ := mem_early.mp hx
  refine ⟨_,w.point_of_lane a hs,ht,?_⟩
  intro y hy hy'
  obtain ⟨q,hq,rfl⟩ := hy.lane
  exact hmax q (mem_early.mpr ⟨hq,hy'⟩)

variable {w}

theorem Floor.locate (h : w.Floor a x) (u : Tile b l d) (g : Visits a b l) :
    w.In b l x := by
  apply mem_sdiff.mpr
  constructor
  · by_contra hn
    obtain ⟨r,hr,ht⟩ := (w.live u g (show w.Around a (w.axis a) by unfold Around; omega)).2
    have hu := w.gap_sub _ _ hr
    obtain ⟨hz,hi⟩ := w.to_point hu hr a
    exact not_lt.mpr (h.2.2 _ (w.point_of_lane a hu) ((mem_new hu).mp ht))
      ((w.after u g (point_zone h.1) hn).2 _ hz hi)
  · intro hn
    exact not_lt.mpr h.2.1 (w.before u g (point_zone h.1) hn).1

theorem Roof.locate (h : w.Roof a x) (u : Tile b l d) (g : Visits a b l) :
    w.In b l x := by
  apply mem_sdiff.mpr
  constructor
  · by_contra hn
    exact not_lt.mpr (w.after u g (point_zone h.1) hn).1 h.2.1
  · intro hn
    obtain ⟨r,hr,ht⟩ := (w.live u g (show w.Around a (w.axis a) by unfold Around; omega)).1
    have hu := w.gap_sub _ _ hr
    obtain ⟨hz,hi⟩ := w.to_point hu hr a
    exact not_lt.mpr (h.2.2 _ (w.point_of_lane a hu) (mem_early.mp ht).2)
      ((w.before u g (point_zone h.1) hn).2 _ hz hi)

theorem Floor.threshold (h : w.Floor a x) :
    early w.p w.m (w.axis a) (w.p x) = w.cut (w.axis a) := by
  ext r
  unfold cut
  rw [mem_early,mem_early]
  refine ⟨fun ⟨hr,ht⟩ => ⟨hr,?_⟩,fun ⟨hr,ht⟩ => ⟨hr,lt_of_lt_of_le ht h.2.1⟩⟩
  exact lt_of_not_ge (fun hn => not_lt.mpr (h.2.2 _ (w.point_of_lane a hr) hn) ht)

theorem early_of_gap {b' l' d' : ℤ} (h : w.In b' l' x) (u : Tile b l d)
    (u' : Tile b' l' d') (g : Visits a b l) (hs : b'+l' ≤ b) (hx : w.Zone a x) :
    w.p x < w.t := by
  have := u.low
  have := u.high
  have := u.pos
  have := u'.low
  have := u'.pos
  apply (w.before u g hx ?_).1
  exact w.nested (by omega) (by omega) (by omega) (mem_sdiff.mp h).1

theorem late_of_gap {b' l' d' : ℤ} (h : w.In b' l' x) (u : Tile b l d)
    (u' : Tile b' l' d') (g : Visits a b l) (hs : b+l ≤ b') (hx : w.Zone a x) :
    w.t ≤ w.p x := by
  have := u.low
  have := u.pos
  have := u'.high
  have := u'.pos
  apply (w.after u g hx ?_).1
  intro hn
  exact (mem_sdiff.mp h).2 (w.nested (by omega) (by omega) (by omega) hn)

end Erdos195.Span.Rapid
