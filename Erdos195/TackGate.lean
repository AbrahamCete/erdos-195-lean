import Erdos195.TackMark

/-! # Reading an entire temporal boundary using just the flanking rows -/

namespace Erdos195.Tack
open Erdos195.Span Finset

structure Gate (a b l d : ℤ) : Prop extends Cap b l d where
  left : -1000 ≤ a
  right : a ≤ 1000
  above : b-l+8 ≤ 2048+a
  below : 2048+a ≤ b+l-8

namespace Plot
variable (w : Plot) {a b d l x y i r : ℤ}

def In (b x : ℤ) := x%w.m ∈ w.mark b

theorem lane (w : Plot) (x : ℤ) : x%w.m ∈ row w.m :=
  mem_row.mpr ⟨Int.emod_nonneg _ w.pos.ne',Int.emod_lt_of_pos _ w.pos⟩

theorem in_lane (hr : r ∈ row w.m) : w.In b (i*w.m+r) ↔ r ∈ w.mark b := by
  unfold In
  rw [offset (dvd_refl _),Int.emod_eq_of_lt (mem_row.mp hr).1 (mem_row.mp hr).2]

theorem same {w : Plot} (h : Cap b l d) (hx : w.In b x) (he : y%d = x%d) :
    w.In b y := by
  have hd := (w.mesh h).dv
  exact (w.sheet h).whole h _ hx (mem_cell.mpr ⟨w.lane y,by
    rw [Int.emod_emod_of_dvd _ hd,Int.emod_emod_of_dvd _ hd,he]⟩)

def Near (a i : ℤ) : Prop := w.axis a-24 ≤ i ∧ i ≤ w.axis a+24

theorem read_row (h : Gate a b l d) (hi : w.Near a i) :
    0 ≤ i ∧ i ≤ w.n ∧ w.good i ∧
    (2048+a-2)*w.s ≤ wt (w.cut i) ∧ wt (w.cut i) ≤ (2048+a+2)*w.s := by
  obtain ⟨hl,hu,hm,hp⟩ := w.sample a i h.left h.right hi.1 hi.2
  refine ⟨hl,hu,w.clear a i h.left h.right hi.1 hi.2,?_⟩
  unfold cut
  rw [sub_mul,add_mul (2048+a)]
  omega

private theorem flank (h : Gate a b l d) (hi : w.Near a i) :
    wt (w.mark b \ w.cut i) < l*w.s ∧ wt (w.cut i \ w.mark b) < l*w.s := by
  obtain ⟨hl,hu,hg,h₁,h₂⟩ := w.read_row h hi
  have x := w.sheet h.toCap
  have y := w.close_cut hl hu hg
  constructor
  · apply x.near.diff y h.size
    rw [x.count]
    have := mul_le_mul_of_nonneg_right (show b-(l-4) ≤ 2048+a-2 by have := h.above;omega) w.large.le
    rw [sub_mul] at this
    omega
  · apply y.diff x.near h.size
    rw [x.count]
    have := mul_le_mul_of_nonneg_right (show 2048+a+2 ≤ b+(l-4) by have := h.below;omega) w.large.le
    rw [add_mul b] at this
    omega

theorem gate (h : Gate a b l d) (hx : w.Zone a x) (hy : w.Zone a y)
    (hu : w.In b x) (hv : ¬w.In b y) : w.p x < w.p y := by
  have ip : w.Near a (w.axis a+24) := by unfold Near;omega
  have im : w.Near a (w.axis a-24) := by unfold Near;omega
  have hm := w.pos
  have hd := (w.mesh h.toCap).dv
  have se : x%d ≠ y%d := fun he => hv (same h.toCap hu he.symm)
  obtain ⟨r,hr,he⟩ : ∃ r ∈ cell w.m d (x%w.m), r ∈ w.cut (w.axis a+24) := by
    apply wt_find
    refine lt_of_le_of_lt (wt_mono (sdiff_subset_sdiff
      ((w.sheet h.toCap).whole h.toCap _ hu) Subset.rfl)) ?_
    rw [cell_wt h.dy.pos (mul_nonneg h.pos.le w.large.le) (w.scale h.toCap)]
    exact (w.flank h ip).1
  obtain ⟨z,hz,ht⟩ : ∃ z ∈ cell w.m d (y%w.m), z ∉ w.cut (w.axis a-24) := by
    by_contra! h'
    have hh : cell w.m d (y%w.m) ⊆ w.cut (w.axis a-24) \ w.mark b := by
      intro z hz
      refine mem_sdiff.mpr ⟨h' z hz,fun hc => hv ?_⟩
      exact (w.sheet h.toCap).whole h.toCap z hc
        (mem_cell.mpr ⟨w.lane _,(mem_cell.mp hz).2.symm⟩)
    have hg := lt_of_le_of_lt (wt_mono hh) (w.flank h im).2
    rw [cell_wt h.dy.pos (mul_nonneg h.pos.le w.large.le) (w.scale h.toCap)] at hg
    omega
  obtain ⟨hrm,hxr⟩ := mem_cell.mp hr
  obtain ⟨hzm,hyz⟩ := mem_cell.mp hz
  rw [Int.emod_emod_of_dvd _ hd] at hxr hyz
  have hp := w.read_row h ip
  have hn := w.read_row h im
  have hlr := mem_row.mp hrm
  have hlz := mem_row.mp hzm
  refine w.board.glide (x := (w.axis a+24)*w.m+r) (y := (w.axis a-24)*w.m+z)
    (w.clear_axis h.left h.right) le_rfl (by omega)
    (w.mesh h.toCap) h.toCap.bound ?_ ?_ (hx.close h.left h.right) (hy.close h.left h.right)
    ?_ ?_ (by rw [offset hd,hxr]) (by rw [offset hd,hyz]) (by rwa [offset hd,offset hd,hxr,hyz]) ?_
  · exact by_row hm hp.1 hp.2.1 hlr.1 hlr.2 (by rw [add_mul];omega) (by rw [add_mul];omega)
  · exact by_row hm hn.1 hn.2.1 hlz.1 hlz.2 (by rw [sub_mul];omega) (by rw [sub_mul];omega)
  · rw [add_mul];unfold Zone at hx;omega
  · rw [sub_mul];unfold Zone at hy;omega
  · exact lt_of_lt_of_le (mem_early.mp he).2 ((mem_new hzm).mp ht)

end Plot

end Erdos195.Tack
