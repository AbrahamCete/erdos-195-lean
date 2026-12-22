import Erdos195.TackDigits

/-! # Moving a gate by more than the permitted slack forces time order -/

namespace Erdos195.Tack
open Erdos195.Span Finset

namespace Plot
variable (w : Plot) {a b d l x i r v q e f y : ℤ}

structure Next (a b x : ℤ) : Prop where
  point : w.Point a x
  out : ¬w.In b x
  least : ∀ z, w.Point a z → ¬w.In b z → w.p x ≤ w.p z

theorem pick (h : Cap b l d) (hb : b < 4096) (a : ℤ) : ∃ x, w.Next a b x := by
  let A := row w.m \ w.mark b
  have hh : 0 < wt A := by
    unfold A
    rw [wt_diff (w.sheet h).sub,(w.sheet h).count,wt_row w.pos.le,w.width]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right hb w.large)
  obtain ⟨r,hr⟩ := wt_exists hh
  obtain ⟨r,hr,hmin⟩ := A.exists_min_image (fun z => w.p (w.axis a*w.m+z)) ⟨_,hr⟩
  obtain ⟨hs,hg⟩ := mem_sdiff.mp hr
  refine ⟨_,w.point_of_lane a hs,mt (w.in_lane hs).mp hg,?_⟩
  intro z hz hn
  obtain ⟨u,hu,rfl⟩ := hz.lane
  exact hmin _ (mem_sdiff.mpr ⟨hu,mt (w.in_lane hu).mpr hn⟩)

variable {w}

theorem Next.into (h : w.Next a b x) (hb : Cap b l d)
    (hq : Gate a q e f) (h₁ : b < q) : w.In q x := by
  have hs : 0 < wt (w.mark q \ w.mark b) := by
    apply lt_of_lt_of_le _ (wt_inc _ _)
    rw [(w.sheet hq.toCap).count,(w.sheet hb).count]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right h₁ w.large)
  obtain ⟨r,hr⟩ := wt_exists hs
  obtain ⟨hg,ho⟩ := mem_sdiff.mp hr
  have hl := (w.sheet hq.toCap).sub hg
  have hp := w.point_of_lane a hl
  by_contra hn
  exact (h.least _ hp (mt (w.in_lane hl).mp ho)).not_gt
    (w.gate hq (point_zone hp) (point_zone h.point) ((w.in_lane hl).mpr hg) hn)

private theorem Next.cost (h : w.Next a b x) (hb : Cap b l d) :
    wt (early w.p w.m (w.axis a) (w.p x)) ≤ b*w.s := by
  rw [← (w.sheet hb).count]
  apply wt_mono
  intro r hr
  obtain ⟨hs,ht⟩ := mem_early.mp hr
  by_contra hn
  exact (h.least _ (w.point_of_lane a hs) (mt (w.in_lane hs).mp hn)).not_gt ht

theorem Next.cross (h : w.Next a b x) (hb : Gate a b l d)
    (hq : Gate v q e f) (hv : a < v) (hs : b+(v-a)+8 ≤ q)
    (hy : w.Zone v y) (hn : ¬w.In q y) : w.p x < w.p y := by
  by_contra! hle
  have he : q*w.s ≤ wt (early w.p w.m (w.axis v) (w.p x)) := by
    rw [←(w.sheet hq.toCap).count]
    apply wt_mono
    intro r hr
    have hl := (w.sheet hq.toCap).sub hr
    exact mem_early.mpr ⟨hl,lt_of_lt_of_le (w.gate hq (point_zone (w.point_of_lane v hl)) hy
      ((w.in_lane hl).mpr hr) hn) hle⟩
  have ha := w.read_row hb (show w.Near a (w.axis a) by unfold Near;omega)
  have hz := w.read_row hq (show w.Near v (w.axis v) by unfold Near;omega)
  have hv' : w.axis a ≤ w.axis v := add_le_add_right
    (mul_le_mul_of_nonneg_right hv.le (by have := w.stride;omega)) _
  have hx := w.flow _ _ (w.p x) ha.1 hv' hz.2.1 ha.2.2.1 hz.2.2.1
  have hc := h.cost hb.toCap
  have hu := hz.2.2.2.2
  have hl := ha.2.2.2.1
  unfold cut at hu hl
  have hh := mul_le_mul_of_nonneg_right hs w.large.le
  simp only [add_mul,sub_mul] at hu hl hh
  have := w.large
  omega

end Plot

end Erdos195.Tack
