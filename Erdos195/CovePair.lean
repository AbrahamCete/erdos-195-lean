import Erdos195.GaleFault

/-! # A single cut cannot separate two adjacent pairs -/

namespace Erdos195.Cove
open Erdos195.Gale Finset

variable {p : Ranking} {T : ℕ} {l r x d : ℤ}

private theorem edge (w : Field p T (-60) 63)
    (a : paint p T 0 = paint p T 1) (b : paint p T 0 ≠ paint p T 2)
    (c : paint p T 0 ≠ paint p T 3) : False := by
  have f : Fault p T (stripe p T 0) 0 3 :=
    ⟨by decide,by decide,rfl,((stripe_eq (by decide : (0:ℤ)%2 ≠ 3%2)).mpr c).symm⟩
  have g : Tag p T 1 := by unfold Tag;norm_num;exact a ▸ b
  obtain ⟨i,j,h,hi,hj,e⟩ := w.shorten f (by decide) (by decide) (by decide)
  have he : j=i+1 := by have := h.odd;have := e.drop;have := e.pos;omega
  subst j
  have t : Tag p T i := (stripe_eq h.odd).mp (h.left.trans h.right.symm)
  have ht : stripe p T i = stripe p T 1 := by
    rcases le_total i 1 with u|u
    · exact w.phase (by omega) (by decide) u t g
    · exact (w.phase (by decide) (by omega) u g t).symm
  have v := h.left
  unfold stripe at *
  omega

/-- Two sites of one color force at least one of the next two sites
to have that color. The step may be signed. -/
theorem echo (w : Field p T l r) (hd : d ≠ 0)
    (hl : Inside l r (x+(-60)*d)) (hr : Inside l r (x+63*d))
    (h : paint p T x = paint p T (x+d)) :
    paint p T x = paint p T (x+2*d) ∨ paint p T x = paint p T (x+3*d) := by
  by_contra! e
  apply edge (w.line hd hl hr)
  · simpa only [paint.sub,zero_mul,add_zero,one_mul] using h
  · simpa only [paint.sub,zero_mul,add_zero] using e.1
  · simpa only [paint.sub,zero_mul,add_zero] using e.2

end Erdos195.Cove
