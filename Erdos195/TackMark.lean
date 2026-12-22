import Erdos195.TackPlot

/-! # The cut only needs to be nested at coarse dyadic boundaries -/

namespace Erdos195.Tack
open Erdos195.Span Finset

/-- A rank boundary, in units of one 4096th. Its classes have size
`l` units, at mesh `d`. -/
structure Cap (b l d : ℤ) : Prop where
  low : 0 ≤ b
  high : b ≤ 4096
  size : 8 ≤ l
  dy : Dy d
  area : d*l = 4096
  align : l ∣ b

variable {a b d l : ℤ}

theorem Cap.pos (h : Cap b l d) : 0 < l := lt_of_lt_of_le (by decide) h.size

theorem Cap.bound (h : Cap b l d) : d ≤ 4096 := by
  have := mul_le_mul_of_nonneg_left (show 1 ≤ l from h.pos) h.dy.pos.le
  rw [h.area,mul_one] at this
  exact this

namespace Plot
variable (w : Plot)

def CloseTo (A : Bits) : Prop :=
  ∃ i, 0 ≤ i ∧ i ≤ w.n ∧ w.good i ∧ 2*wt (A \ w.cut i) < w.s ∧
    2*wt (w.cut i \ A) < w.s

structure Sample (b : ℤ) (A : Bits) : Prop where
  sub : A ⊆ row w.m
  count : wt A = b*w.s
  near : w.CloseTo A
  whole : ∀ {l d}, Cap b l d → Whole w.m d A

private theorem read (b : ℤ) (hb : 0 ≤ b ∧ b ≤ 4096) :
    ∃ A, w.Sample b A := by
  obtain ⟨i,u,v⟩ := w.charts b hb.1 hb.2
  let A := early w.p w.m i u
  refine ⟨A,early_sub _ _ _ _,v.count,⟨i,v.lo,v.hi,v.good,?_⟩,
    fun h => v.whole h.dy h.pos h.area h.align⟩
  have he := v.near
  rw [←v.count] at he
  change 2*|wt (w.cut i)-wt A| < w.s at he
  rw [abs_eq_max_neg] at he
  have hw := w.large
  have h : A ⊆ w.cut i ∨ w.cut i ⊆ A := by
    rcases le_total u w.t with ht|ht
    · exact .inl fun _ hx => mem_early.mpr ⟨(mem_early.mp hx).1,((mem_early.mp hx).2.trans_le ht)⟩
    · exact .inr fun _ hx => mem_early.mpr ⟨(mem_early.mp hx).1,((mem_early.mp hx).2.trans_le ht)⟩
  rcases h with h|h
  · rw [sdiff_eq_empty_iff_subset.mpr h,wt_empty,wt_diff h]; omega
  · rw [sdiff_eq_empty_iff_subset.mpr h,wt_empty,wt_diff h]; omega

noncomputable def mark (b : ℤ) := if h : 0 ≤ b ∧ b ≤ 4096 then (w.read b h).choose else ∅

theorem sheet (h : Cap b l d) : w.Sample b (w.mark b) := by
  have hb := And.intro h.low h.high
  rw [mark,dite_eq_left hb]
  exact (w.read b hb).choose_spec

theorem scale (h : Cap b l d) : w.m = d*(l*w.s) := by
  rw [← mul_assoc,h.area,w.width]

theorem mesh (h : Cap b l d) : Mesh w.m d := ⟨h.dy,_,w.scale h⟩

theorem close_cut {i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ w.n) (hg : w.good i) :
    w.CloseTo (w.cut i) :=
  ⟨i,hi,hi',hg,by simp [w.large],by simp [w.large]⟩

private theorem CloseTo.overlap {w : Plot} {A B : Bits}
    (h : w.CloseTo A) (g : w.CloseTo B) :
    wt (A \ B) < 4*w.s ∨ wt (B \ A) < 4*w.s := by
  obtain ⟨i,hi,hi',hig,ha,ha'⟩ := h
  obtain ⟨j,hj,hj',hjg,hb,hb'⟩ := g
  have := w.large
  rcases le_total i j with hij|hji
  · have hh := w.loss i j hi hij hj' hig hjg
    change wt (w.cut i \ w.cut j) ≤ 3*w.s at hh
    have := wt_jump B (w.cut i) A
    have := wt_jump B (w.cut j) (w.cut i)
    exact .inl (by omega)
  · have hh := w.loss j i hj hji hi' hjg hig
    change wt (w.cut j \ w.cut i) ≤ 3*w.s at hh
    have := wt_jump A (w.cut j) B
    have := wt_jump A (w.cut i) (w.cut j)
    exact .inr (by omega)

theorem CloseTo.diff {w : Plot} {A B : Bits} {l : ℤ}
    (h : w.CloseTo A) (g : w.CloseTo B) (hl : 8 ≤ l)
    (hs : wt A - wt B ≤ (l-4)*w.s) : wt (A \ B) < l*w.s := by
  have := w.large
  have hh := wt_shift A B
  have := mul_le_mul_of_nonneg_right hl w.large.le
  rw [sub_mul] at hs
  rcases h.overlap g with h|h <;> omega

theorem nested (h : Cap a l d) (g : Cap b l d) (hab : a ≤ b) :
    w.mark a ⊆ w.mark b := by
  have u := w.sheet h
  have v := w.sheet g
  have lc := u.near.diff v.near h.size (by
    rw [u.count,v.count]
    have := mul_le_mul_of_nonneg_right hab w.large.le
    exact le_trans (by omega : a*w.s-b*w.s ≤ 0)
      (mul_nonneg (by have := h.size;omega) w.large.le))
  intro x hx
  by_contra hn
  have hh := (u.whole h).diff (v.whole g) u.sub
  have := wt_mono (hh x (mem_sdiff.mpr ⟨hx,hn⟩))
  rw [cell_wt h.dy.pos (mul_nonneg h.pos.le w.large.le) (w.scale h)] at this
  omega

end Plot

end Erdos195.Tack
