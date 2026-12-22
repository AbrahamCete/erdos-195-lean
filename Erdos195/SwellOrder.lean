import Erdos195.SwellEast
import Erdos195.SpanGlide

/-! # On a flat row the classes are totally separated

This is asserted only in the neighbourhood of that row. The positions
of the rows and their class orders can depend on the clock.
-/

namespace Erdos195.Swell
open Erdos195.Span Chord

variable {p : Ranking} {m i x y d z : ℤ}

private theorem from_room (h : Room m i x) : Near m (i*m) x := by
  unfold Room at h;unfold Near;omega

private theorem from_near {c : ℤ} (h : Near m c x) : Chord.Band (c-65536*m) (c+65536*m) x := by
  unfold Near at h;unfold Chord.Band;omega

theorem Purse.chord (w : Purse p m) (hi : 0 ≤ i) (h : Tranquil p m (i*m))
    (hx : Room m i x) (hy : Room m i y) (hd : Dy d) (hb : d ≤ Q)
    (he : y = x+d*z) (ho : z%2 = 1) (hf : Fast p d x) : p x < p y := by
  have hh := mul_nonneg hi w.pos.le
  have hne : x ≠ y := by
    intro g
    exact (mul_ne_zero hd.pos.ne' (show z ≠ 0 by omega)) (by omega)
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact w.east hh h (from_room hx) (from_room hy) hd hb he ho hl hf
  have ha : Near m (i*m) (2*y-x) := by unfold Near;unfold Room at *;omega
  have hc : Near m (i*m) (2*x-y) := by unfold Near;unfold Room at *;omega
  have h₁ := Flat.preserve h hd.pos hd (hb.trans (by decide)) (from_near (from_room hx))
    (from_near ha) (show 2*y-x=x+2*d*z by rw [he];ring)
  have h₂ := w.east hh h ha (from_room hy) hd hb
    (show y = 2*y-x+d*(-z) by rw [mul_neg];omega) (by omega) (by omega) (h₁.mpr hf)
  have h₃ := w.east hh h (from_room hx) hc hd hb
    (show 2*x-y = x+d*(-z) by rw [mul_neg];omega) (by omega) (by omega) hf
  refine (lt_or_gt_of_ne (w.inj.ne hne)).resolve_right ?_
  intro g
  have hh' := w.free (2*y-x) y h₂
  rw [show 2*y-(2*y-x)=x by omega,show 3*y-2*(2*y-x)=2*x-y by omega] at hh'
  exact hh' g h₃

theorem Purse.regular (w : Purse p m) (hi : 0 ≤ i) (h : Tranquil p m (i*m)) :
    Regular (stamp p) m i := by
  intro d x y u v hd hb hx hy hu hv hu' hv' hne hp
  obtain ⟨g,j,k,l,hg,hg',hg'',h₁,h₂,h₃,hj,hk,hl⟩ := split_dyadic hd hu' hv' hne
  have hf : Fast p g x := by
    by_contra hn
    have := (Flat.toggle h hg' hg (show g ≤ 4*Q by unfold Q at *;omega)
      (from_near (from_room hx)) (from_near (from_room hy)) h₁ hj).mpr hn
    have := w.chord hi h hy hx hg (hg''.trans hb)
      (show x=y+g*(-j) by rw [mul_neg];omega) (by omega) this
    exact (not_lt.mpr this.le) (Int.ofNat_lt.mp hp)
  have hu' := Flat.preserve h hg' hg (show g ≤ 4*Q by unfold Q at *;omega)
    (from_near (from_room hx)) (from_near (from_room hu))
    (show u=x+2*g*(k/2) by rw [show 2*g*(k/2)=g*(2*(k/2)) by ring,
      show 2*(k/2)=k by omega];exact h₂)
  exact Int.ofNat_lt.mpr (w.chord hi h hu hv hg (hg''.trans hb)
    (show v=u+g*(l-k) by rw [mul_sub];omega) (by omega) (hu'.mpr hf))

end Erdos195.Swell
