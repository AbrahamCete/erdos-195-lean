import Erdos195.SpanMark

/-! # A binary-scale interval of the counter is one class of lanes -/

namespace Erdos195.Span
open Finset

/-- The left boundary is measured from the middle, in units of S.
The last field gives the spacing in space. -/
structure Tile (b l d : ℤ) : Prop where
  low : -2048 ≤ b
  high : b+l ≤ 2048
  pos : 0 < l
  res : l ∣ 2048+b
  dy : Dy d
  size : d*l = 4096

theorem Tile.bound {b l d : ℤ} (w : Tile b l d) : d ≤ 4096 :=
  (le_mul_of_one_le_right w.dy.pos.le (show 1 ≤ l from w.pos)).trans w.size.le

structure Visits (a b l : ℤ) : Prop where
  low : -900 ≤ a
  high : a ≤ 900
  starts : b < a
  ends : a < b+l

namespace Rapid

variable (w : Rapid) {b l d e a i f u x y : ℤ}

noncomputable def gap (b l : ℤ) := w.mark (2048+b+l) \ w.mark (2048+b)

def In (b l x : ℤ) : Prop := x%w.m ∈ w.gap b l

theorem mesh (h : Tile b l d) : Mesh w.m d :=
  ⟨h.dy,⟨l*w.s,by rw [← mul_assoc,h.size,w.width]⟩⟩

theorem lower (h : Tile b l d) : Whole w.m d (w.mark (2048+b)) := by
  obtain ⟨hb,hb',hl,hr,hd,he⟩ := h
  exact w.whole (by omega) (by omega) hd hl he hr

theorem upper (h : Tile b l d) : Whole w.m d (w.mark (2048+b+l)) := by
  obtain ⟨hb,hb',hl,hr,hd,he⟩ := h
  exact w.whole (by omega) (by omega) hd hl he (Int.dvd_add hr (dvd_refl _))

theorem gap_sub (b l : ℤ) : w.gap b l ⊆ row w.m := sdiff_subset.trans (w.mark_sub _)

theorem gap_size (h : Tile b l d) : wt (w.gap b l) = l*w.s := by
  have := h.low
  have := h.high
  have := h.pos
  unfold gap
  rw [wt_diff (w.nested (by omega) (by omega) (by omega)),
    w.mark_wt (by omega) (by omega), w.mark_wt (by omega) (by omega)]
  ring

theorem gap_eq (h : Tile b l d) : ∃ r, w.gap b l = cell w.m d r := by
  have g : Whole w.m d (w.gap b l) := (w.upper h).diff (w.lower h) (w.mark_sub _)
  exact g.class_of_size h.dy.pos (mul_pos h.pos w.large)
    (by rw [← mul_assoc,h.size,w.width]) (w.gap_size h)

theorem at_lane (hx : x ∈ row w.m) : w.In b l x ↔ x ∈ w.gap b l := by
  rw [mem_row] at hx
  unfold In; rw [Int.emod_eq_of_lt hx.1 hx.2]

theorem member (h : Tile b l d) : ∃ x, w.In b l x := by
  obtain ⟨x,hx⟩ := wt_exists (show 0 < wt (w.gap b l) by
    rw [w.gap_size h]; exact mul_pos h.pos w.large)
  exact ⟨x,(w.at_lane (w.gap_sub _ _ hx)).mpr hx⟩

variable {w}

theorem In.iff_mod (hx : w.In b l x) (h : Tile b l d) : w.In b l y ↔ y%d = x%d := by
  obtain ⟨r,hr⟩ := w.gap_eq h
  have hs : y%w.m ∈ row w.m := mem_row.mpr
    ⟨Int.emod_nonneg _ w.pos.ne',Int.emod_lt_of_pos _ w.pos⟩
  unfold In at *
  rw [hr,mem_cell,Int.emod_emod_of_dvd _ (w.mesh h).dv] at hx
  rw [hr,mem_cell,Int.emod_emod_of_dvd _ (w.mesh h).dv,and_iff_right hs,hx.2]

theorem In.same (hx : w.In b l x) (hy : w.In b l y) (h : Tile b l d) : x%d = y%d :=
  (hy.iff_mod h).mp hx

theorem In.cover (hx : w.In b l x) (h : Tile b l d) (hu : Tile a u f)
    (hl : a ≤ b) (hr : b+l ≤ a+u) : w.In a u x := by
  have := h.low
  have := h.high
  have := h.pos
  have := hu.low
  have := hu.high
  have := hu.pos
  obtain ⟨hs,ht⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨w.nested (by omega) ?_ (by omega) hs,
    fun g => ht (w.nested (by omega) ?_ (by omega) g)⟩ <;> omega

theorem In.separate (hx : w.In b l x) (hy : w.In a u y) (h : Tile b l d)
    (hu : Tile a u f) (ht : b+l ≤ a) : x%d ≠ y%d := by
  intro he
  have := h.low
  have := h.pos
  have := hu.high
  have := hu.pos
  obtain ⟨hs,_⟩ := mem_sdiff.mp ((hx.iff_mod h).mpr he.symm)
  exact (mem_sdiff.mp hy).2 (w.nested (by omega) (by omega) (by omega) hs)

theorem other_bit {x y z d : ℤ} (hy : y%d = x%d) (hz : z%d = x%d)
    (hy' : y%(2*d) ≠ x%(2*d)) (hz' : z%(2*d) ≠ x%(2*d)) :
    y%(2*d) = z%(2*d) := by
  obtain ⟨i,hi⟩ := Int.modEq_iff_dvd.mp (show y ≡ x [ZMOD d] from hy)
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp (show z ≡ x [ZMOD d] from hz)
  have parity (a i : ℤ) (he : x-a = d*i) (hn : a%(2*d) ≠ x%(2*d)) : i%2 = 1 := by
    by_contra h
    obtain ⟨k,hk⟩ : (2:ℤ) ∣ i := Int.dvd_iff_emod_eq_zero.mpr (by omega)
    exact hn (Int.modEq_iff_dvd.mpr ⟨k,by rw [he,hk];ring⟩)
  have := parity y i hi hy'
  have := parity z j hj hz'
  obtain ⟨k,hk⟩ : (2:ℤ) ∣ i-j := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  apply Int.modEq_iff_dvd.mpr
  refine ⟨k,?_⟩
  rw [show z-y = (x-y)-(x-z) by ring,hi,hj,← mul_sub,hk]
  ring

theorem In.sibling (hx : w.In b l x) (h : Tile b l (2*d)) (hu : Tile a l (2*d))
    (hf : Tile u (2*l) d) (hb : b = u ∧ a = u+l ∨ a = u ∧ b = u+l)
    (he : y%d = x%d) (hn : y%(2*d) ≠ x%(2*d)) : w.In a l y := by
  have := h.pos
  obtain ⟨z,hz⟩ := w.member hu
  have hu' := (hz.cover hu hf (by omega) (by omega)).same (hx.cover h hf (by omega) (by omega)) hf
  have hv : z%(2*d) ≠ x%(2*d) := by
    rcases hb with g|g
    · exact (hx.separate hz h hu (by omega)).symm
    · exact hz.separate hx hu h (by omega)
  exact (hz.iff_mod hu).mpr (other_bit he hu' hn hv)

end Rapid
end Erdos195.Span
