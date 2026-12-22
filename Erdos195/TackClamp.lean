import Erdos195.TackSwing

/-! # Two changes of gate leave no possible escape -/

namespace Erdos195.Tack
open Erdos195.Span

namespace Plot
variable (w : Plot)

def dual : Plot where
  p := reverse w.p w.m w.n
  m := w.m
  n := w.n
  t := 1-w.t
  s := w.s
  c := w.n-w.c
  j := w.j
  good := fun i => w.good (w.n-i)
  board := w.board.rev
  charts := w.charts.rev w.pos w.width
  width := w.width
  large := w.large
  stride := w.stride
  loss := by
    intro i k hi hk he gi gk
    have := reverse_gain w.p w.m w.n k i w.t
    have := w.loss (w.n-k) (w.n-i) (by omega) (by omega) (by omega) gk gi
    omega
  flow := by
    intro i k u hi h he gi gk
    have := w.flow (w.n-k) (w.n-i) (1-u) (by omega) (by omega) (by omega) gk gi
    have h₁ := reverse_count w.pos w.p w.n i (1-u)
    have h₂ := reverse_count w.pos w.p w.n k (1-u)
    rw [sub_sub_cancel] at h₁ h₂
    rw [h₁,h₂,reverse_count w.pos,reverse_count w.pos]
    omega
  clear := by
    intro a i ha ha' hi hi'
    exact w.clear (-a) (w.n-i) (by omega) (by omega) (by rw [neg_mul];omega) (by rw [neg_mul];omega)
  sample := by
    intro a i ha ha' hi hi'
    have h := w.sample (-a) (w.n-i) (by omega) (by omega)
      (by rw [neg_mul];omega) (by rw [neg_mul];omega)
    rw [add_mul,neg_mul] at h
    rw [reverse_count w.pos,add_mul]
    have := w.width
    omega

variable {w} {a u v y z : ℤ}

theorem point_dual (h : w.Point a y) : w.dual.Point (-a) (mirror w.m w.n y) := by
  unfold Point at h ⊢
  have he : w.dual.axis (-a)*w.dual.m = w.n*w.m - w.axis a*w.m := by
    simp only [axis,dual]; ring
  rw [he]
  change _ ∧ _ < _ + w.m
  unfold mirror; rw [add_mul,one_mul]; omega

theorem point_back (h : w.dual.Point (-a) y) : w.Point a (mirror w.m w.n y) := by
  unfold Point at h ⊢
  have he : w.dual.axis (-a)*w.dual.m = w.n*w.m - w.axis a*w.m := by
    simp only [axis,dual]; ring
  rw [he] at h
  change _ ∧ _ < _ + w.m at h
  unfold mirror; rw [add_mul,one_mul]; omega

theorem Roof.flip (h : w.Roof a z) : w.dual.Floor (-a) (mirror w.m w.n z) := by
  refine ⟨point_dual h.1,?_,?_⟩
  · have := h.2.1
    simp only [dual,reverse,mirror_twice]
    omega
  · intro y hy ht
    simp only [dual,reverse,mirror_twice] at ht ⊢
    exact neg_le_neg (h.2.2 _ (point_back hy) (by omega))

theorem Floor.flip (h : w.Floor a y) : w.dual.Roof (-a) (mirror w.m w.n y) := by
  refine ⟨point_dual h.1,?_,?_⟩
  · have := h.2.1
    simp only [dual,reverse,mirror_twice]
    omega
  · intro z hz ht
    simp only [dual,reverse,mirror_twice] at ht ⊢
    exact neg_le_neg (h.2.2 _ (point_back hz) (by omega))

/-- The six-row argument needs one choice of y,z and its exact mirror. -/
theorem impossible (w : Plot) : False := by
  obtain ⟨y,hy⟩ := w.floor_exists left.y₁ (by decide)
  obtain ⟨z,hz⟩ := w.roof_exists left.z₀ (by decide)
  have hc : w.p z < w.p y := hz.2.1.trans_le hy.2.1
  have he : y ≠ z := fun e => (ne_of_lt hc) (congrArg w.p e.symm)
  have h₁ : w.p y < w.p (2*y-z) := lt_of_le_of_ne (le_of_not_gt (shut left hy hz))
    (fun e => he (by have := w.board.inj e;omega))
  have h₂ : w.p (2*z-y) < w.p z := by
    have hh := shut right hz.flip (show w.dual.Roof 264 (mirror w.m w.n y) from
      by simpa only [neg_neg] using hy.flip)
    simp only [dual,reverse,mirror_twice] at hh
    rw [show mirror w.m w.n (2*mirror w.m w.n z-mirror w.m w.n y) = 2*z-y
      by unfold mirror;ring] at hh
    exact lt_of_le_of_ne (by omega) (fun e => he (by have := w.board.inj e;omega))
  have hi := (zones hy.1 hz.1 hy.1).1.in_grid (by decide) (by decide)
  have hk : w.Point (-(-72)) z := by simpa only [neg_neg] using hz.1
  have hj := (zones hk hy.1 hk).1.in_grid (by decide) (by decide)
  exact w.board.free hj ((point_zone hz.1).in_grid (by decide) (by decide))
    ((point_zone hy.1).in_grid (by decide) (by decide)) hi (by omega) (by omega) h₂ hc h₁

end Plot

end Erdos195.Tack
