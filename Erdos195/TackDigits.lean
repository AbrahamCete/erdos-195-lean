import Erdos195.TackRead

/-! # A single digit can be flipped with no assumption on its polarity -/

namespace Erdos195.Tack
open Erdos195.Span Finset

namespace Plot
variable {w : Plot} {a b d l x y : ℤ}

private theorem piece (w : Plot) (h : Cap a l d) (g : Cap b l d) (e : b = a+l) :
    ∃ r, w.mark b \ w.mark a = cell w.m d r := by
  have ha := w.sheet h
  have hb := w.sheet g
  apply ((hb.whole g).diff (ha.whole h) hb.sub).class_of_size h.dy.pos
    (mul_pos h.pos w.large) (w.scale h)
  rw [wt_diff (w.nested h g (by have := h.pos;omega)),ha.count,hb.count,e,add_mul]
  ring

theorem digit (h : Cap a l d) (g : Cap b l d) (e : b = a+l)
    (hx : w.In b x) (hx' : ¬w.In a x) (hy : w.In b y) (hy' : ¬w.In a y) :
    x%d = y%d := by
  obtain ⟨r,hr⟩ := w.piece h g e
  have he (z : ℤ) (hz : w.In b z) (hz' : ¬w.In a z) : z%d = r%d := by
    have hc : z%w.m ∈ cell w.m d r := hr ▸ (mem_sdiff.mpr ⟨hz,hz'⟩ :
      z%w.m ∈ w.mark b \ w.mark a)
    have hh := (mem_cell.mp hc).2
    rwa [Int.emod_emod_of_dvd _ (w.mesh h).dv] at hh
  exact (he _ hx hx').trans (he _ hy hy').symm

theorem inherit_mark (h : Cap a l d) (g : Cap b l d) (e : a ≤ b) (hx : w.In a x) :
    w.In b x := w.nested h g e hx

theorem first_half (hx : w.In 2048 x) (he : y%2 = x%2) : w.In 2048 y :=
  same (l := 2048) (by exact ⟨by decide,by decide,by decide,⟨1,rfl⟩,by decide,by decide⟩) hx he

theorem same_half (hx : w.In 2048 x) (hy : w.In 2048 y) : x%2 = y%2 := by
  have h : Cap 2048 2048 2 := ⟨by decide,by decide,by decide,⟨1,rfl⟩,by decide,by decide⟩
  have hs := w.sheet h
  obtain ⟨r,hr⟩ := (hs.whole h).class_of_size h.dy.pos (mul_pos h.pos w.large) (w.scale h) hs.count
  unfold In at hx hy
  rw [hr] at hx hy
  have he := (mem_cell.mp hx).2.trans (mem_cell.mp hy).2.symm
  rwa [Int.emod_emod_of_dvd _ (w.mesh h).dv,Int.emod_emod_of_dvd _ (w.mesh h).dv] at he

theorem quarter (hx : w.In 2048 x) (ho : ¬w.In 1024 x) (he : y%2 = x%2) (hn : y%4 ≠ x%4) :
    w.In 1024 y := by
  by_contra ht
  exact hn (digit (l := 1024)
    ⟨by decide,by decide,by decide,⟨2,rfl⟩,by decide,by decide⟩
    ⟨by decide,by decide,by decide,⟨2,rfl⟩,by decide,by decide⟩
    rfl (first_half hx he) ht hx ho)

end Plot

end Erdos195.Tack
