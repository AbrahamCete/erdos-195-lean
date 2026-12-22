import Erdos195.TackGate

/-! # Exact rank witnesses at a gate -/

namespace Erdos195.Tack
open Erdos195.Span Finset

namespace Plot
variable (w : Plot) {a b d l x i r : ℤ}

private theorem under (h : Gate a b l d) (hb : b+3 ≤ 2048+a) :
    ∃ r, w.Point a r ∧ ¬w.In b r ∧ w.p r < w.t := by
  have hc := w.read_row h (show w.Near a (w.axis a) by unfold Near;omega)
  obtain ⟨r,hr⟩ : ∃ r, r ∈ w.cut (w.axis a) \ w.mark b := by
    apply wt_exists
    apply lt_of_lt_of_le _ (wt_inc _ _)
    rw [(w.sheet h.toCap).count]
    have := mul_lt_mul_of_pos_right (show b < 2048+a-2 by omega) w.large
    omega
  obtain ⟨he,hm⟩ := mem_sdiff.mp hr
  obtain ⟨hr',ht⟩ := mem_early.mp he
  exact ⟨_,w.point_of_lane a hr',mt (w.in_lane hr').mp hm,ht⟩

private theorem over (h : Gate a b l d) (hb : 2048+a+3 ≤ b) :
    ∃ r, w.Point a r ∧ w.In b r ∧ w.t ≤ w.p r := by
  have hc := w.read_row h (show w.Near a (w.axis a) by unfold Near;omega)
  obtain ⟨r,hr⟩ : ∃ r, r ∈ w.mark b \ w.cut (w.axis a) := by
    apply wt_exists
    apply lt_of_lt_of_le _ (wt_inc _ _)
    rw [(w.sheet h.toCap).count]
    have := mul_lt_mul_of_pos_right (show 2048+a+2 < b by omega) w.large
    omega
  obtain ⟨hm,he⟩ := mem_sdiff.mp hr
  have hr' := (w.sheet h.toCap).sub hm
  exact ⟨_,w.point_of_lane a hr',(w.in_lane hr').mpr hm,(mem_new hr').mp he⟩

theorem before (h : Gate a b l d) (hb : b+3 ≤ 2048+a)
    (hx : w.Zone a x) (hi : w.In b x) : w.p x < w.t := by
  obtain ⟨r,hr,hn,ht⟩ := w.under h hb
  exact (w.gate h hx (point_zone hr) hi hn).trans ht

theorem after (h : Gate a b l d) (hb : 2048+a+3 ≤ b)
    (hx : w.Zone a x) (hi : ¬w.In b x) : w.t ≤ w.p x := by
  obtain ⟨r,hr,hn,ht⟩ := w.over h hb
  exact ht.trans (w.gate h (point_zone hr) hx hn hi).le

theorem floor_exists (h : Gate a b l d) (hb : 2048+a+3 ≤ b) : ∃ x, w.Floor a x := by
  obtain ⟨r,hr,_,ht⟩ := w.over h hb
  obtain ⟨r,hrm,rfl⟩ := hr.lane
  let A := row w.m \ w.cut (w.axis a)
  have he : r ∈ A := mem_sdiff.mpr ⟨hrm,(mem_new hrm).mpr ht⟩
  obtain ⟨x,hx,hmin⟩ := A.exists_min_image (fun z => w.p (w.axis a*w.m+z)) ⟨_,he⟩
  obtain ⟨hs,hg⟩ := mem_sdiff.mp hx
  refine ⟨_,w.point_of_lane a hs,(mem_new hs).mp hg,?_⟩
  intro y hy hy'
  obtain ⟨q,hq,rfl⟩ := hy.lane
  exact hmin q (mem_sdiff.mpr ⟨hq,(mem_new hq).mpr hy'⟩)

theorem roof_exists (h : Gate a b l d) (hb : b+3 ≤ 2048+a) : ∃ x, w.Roof a x := by
  obtain ⟨r,hr,_,ht⟩ := w.under h hb
  obtain ⟨r,hrm,rfl⟩ := hr.lane
  obtain ⟨x,hx,hmax⟩ := (w.cut (w.axis a)).exists_max_image
    (fun z => w.p (w.axis a*w.m+z)) ⟨r,mem_early.mpr ⟨hrm,ht⟩⟩
  obtain ⟨hs,hg⟩ := mem_early.mp hx
  refine ⟨_,w.point_of_lane a hs,hg,?_⟩
  intro y hy hy'
  obtain ⟨q,hq,rfl⟩ := hy.lane
  exact hmax q (mem_early.mpr ⟨hq,hy'⟩)

variable {w}

theorem Floor.low (p : w.Floor a x) (h : Gate a b l d) (hb : b+3 ≤ 2048+a) :
    ¬w.In b x := fun hi => p.2.1.not_gt (w.before h hb (point_zone p.1) hi)

theorem Floor.high (p : w.Floor a x) (h : Gate a b l d) (hb : 2048+a+3 ≤ b) :
    w.In b x := by
  by_contra hn
  obtain ⟨r,hr,hi,ht⟩ := w.over h hb
  exact (p.2.2 _ hr ht).not_gt (w.gate h (point_zone hr) (point_zone p.1) hi hn)

theorem Roof.high (p : w.Roof a x) (h : Gate a b l d) (hb : 2048+a+3 ≤ b) :
    w.In b x := by
  by_contra hn
  exact p.2.1.not_ge (w.after h hb (point_zone p.1) hn)

theorem Roof.low (p : w.Roof a x) (h : Gate a b l d) (hb : b+3 ≤ 2048+a) :
    ¬w.In b x := by
  intro hi
  obtain ⟨r,hr,hn,ht⟩ := w.under h hb
  exact (p.2.2 _ hr ht).not_gt (w.gate h (point_zone p.1) (point_zone hr) hi hn)

end Plot

end Erdos195.Tack
