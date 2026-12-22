import Erdos195.SpanCell

/-! # At a single step only one class of lanes can change hands -/

namespace Erdos195.Span
open Finset

variable {p : Clock} {m n i j t x y a b d e : ℤ}

def Handoff (p : Clock) (m i t d a : ℤ) := (∃ x ∈ cell m d a, x ∉ early p m i t) ∧
  ∃ y ∈ cell m d a, y ∈ early p m (i+1) t

theorem Board.exclusive (w : Board p m n) (hd : Mesh m d) (hi : 0 ≤ i) (hi' : i < n)
    (ha : Handoff p m i t d a) (hb : Handoff p m i t d b) : a%d = b%d := by
  obtain ⟨⟨u,hu,hu'⟩,x,hx,hx'⟩ := ha
  obtain ⟨⟨y,hy,hy'⟩,v,hv,hv'⟩ := hb
  obtain ⟨hu₁,hu₂⟩ := mem_cell.mp hu
  obtain ⟨hy₁,hy₂⟩ := mem_cell.mp hy
  obtain ⟨hx₁,hx₂⟩ := mem_cell.mp hx
  obtain ⟨hv₁,hv₂⟩ := mem_cell.mp hv
  have hm := w.pos
  have left (r : ℤ) (hr : r ∈ row m) : Close m n (i*m) (i*m+r) := by
    obtain ⟨hl,hh⟩ := mem_row.mp hr
    exact by_row hm hi hi'.le hl hh le_rfl (by omega)
  have right (r : ℤ) (hr : r ∈ row m) : Close m n (i*m) ((i+1)*m+r) := by
    obtain ⟨hl,hh⟩ := mem_row.mp hr
    exact by_row hm (by omega) (by omega) hl hh (by rw [add_mul,one_mul]; omega)
      (by rw [add_mul,one_mul]; omega)
  have cross (r s : ℤ) (hr : r ∈ row m) (hs : s ∈ row m) : i*m+r ≤ (i+1)*m+s := by
    rw [add_mul,one_mul]
    rw [mem_row] at hr hs
    omega
  by_contra hn
  have h := w.glide hd (right _ hx₁) (left _ hy₁) (left _ hu₁) (right _ hv₁)
    (cross _ _ hu₁ hx₁) (cross _ _ hy₁ hv₁)
    (by rw [offset hd.dv,offset hd.dv,hx₂,hu₂])
    (by rw [offset hd.dv,offset hd.dv,hv₂,hy₂])
    (by rwa [offset hd.dv,offset hd.dv,hx₂,hy₂])
    (lt_of_lt_of_le (mem_early.mp hx').2 ((mem_new hy₁).mp hy'))
  exact not_lt.mpr ((mem_new hu₁).mp hu') (h.trans (mem_early.mp hv').2)

theorem change_handoff (h : x ∈ early p m (i+1) t \ early p m i t) (d : ℤ) :
    Handoff p m i t d x := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  have : x ∈ cell m d x := mem_cell.mpr ⟨early_sub _ _ _ _ h₁,rfl⟩
  exact ⟨⟨x,this,h₂⟩,x,this,h₁⟩

theorem Board.one (w : Board p m n) (hi : 0 ≤ i) (hi' : i < n) (t : ℤ) :
    gain p m i (i+1) t ≤ 1 := by
  apply wt_small
  intro x hx y hy
  have h := w.exclusive ⟨w.width,dvd_refl _⟩ hi hi' (change_handoff hx m) (change_handoff hy m)
  have hr {z} (hz : z ∈ early p m (i+1) t \ early p m i t) : z%m = z := by
    have := mem_row.mp (early_sub _ _ _ _ (mem_sdiff.mp hz).1)
    exact Int.emod_eq_of_lt this.1 this.2
  rwa [hr hx,hr hy] at h

theorem Board.unit (w : Board p m n) (hi : 0 ≤ i) (hi' : i < n) (t : ℤ) :
    wt (early p m (i+1) t) ≤ wt (early p m i t) + 1 := by
  have h := w.one hi hi' t
  unfold gain at h
  have := wt_inc (early p m i t) (early p m (i+1) t)
  omega

/-- At the first passage of a multiple of the class size every class
is either full or empty. -/
theorem Board.whole (w : Board p m n) (hd : Mesh m d) (he : 0 < e) (hm : m = d*e)
    (hi : 0 ≤ i) (hi' : i < n) (h : wt (early p m i t) < wt (early p m (i+1) t))
    (hv : e ∣ wt (early p m (i+1) t)) : Whole m d (early p m (i+1) t) := by
  have := wt_inc (early p m i t) (early p m (i+1) t)
  obtain ⟨a,ha⟩ := wt_exists (show 0 < wt (early p m (i+1) t \ early p m i t) by omega)
  have hj := w.one hi hi' t
  unfold gain at hj
  have hs : early p m i t ⊆ early p m (i+1) t := by
    intro x hx
    by_contra hy
    have := wt_shift (early p m i t) (early p m (i+1) t)
    have h₀ := wt_zero (show wt (early p m i t \ early p m (i+1) t) ≤ 0 by omega)
    have : x ∈ early p m i t \ early p m (i+1) t := mem_sdiff.mpr ⟨hx,hy⟩
    simp [h₀] at this
  apply Whole.fill_except (a := a) (early_sub _ _ _ _) hd.dy.pos he hm hv
  intro x hx ne y hy
  by_contra hn
  refine ne (w.exclusive hd hi hi' ?_ (change_handoff ha d))
  exact ⟨⟨y,hy,fun h => hn (hs h)⟩,x,mem_cell.mpr ⟨early_sub _ _ _ _ hx,rfl⟩,hx⟩

end Erdos195.Span
