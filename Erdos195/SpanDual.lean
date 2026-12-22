import Erdos195.SpanConflict
import Erdos195.SpanReverse

/-! # The right-hand escape is the dual of the left-hand escape -/

namespace Erdos195.Span.Rapid

variable (w : Rapid)

def dual : Rapid where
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
  first := by rw [reverse_count w.pos,sub_zero,w.last,sub_self]
  last := by rw [reverse_count w.pos,sub_self,w.first,sub_zero]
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

/-- If both rescues fail, the endpoints complete a descending four. -/
theorem choice (w : Rapid) (hu : Band u) (hv : Band v) :
    w.Escape u v ∨ w.dual.Escape v u := by
  obtain ⟨y,z,h⟩ := w.aim hu hv
  have hy := h.floor.1
  have hz := h.roof.1
  have h₁ : w.p z < w.p y := lt_of_lt_of_le h.roof.2.1 h.floor.2.1
  have he : y ≠ z := fun e => (ne_of_lt h₁) (congrArg w.p e.symm)
  rcases lt_or_gt_of_ne (show w.p (2*y-z) ≠ w.p y from
    fun e => he (by have := w.board.inj e;omega)) with hlt | hgt
  · exact .inl ⟨_,_,h,hlt⟩
  have hs : w.p z < w.p (2*z-y) := by
    by_contra! h'
    have ht := lt_of_le_of_ne h' (fun e => he (by have := w.board.inj e;omega))
    unfold Band at hu hv
    exact w.board.free h.backward ((point_zone hz).in_grid (by omega) (by omega))
      ((point_zone hy).in_grid (by omega) (by omega)) h.in_grid (by omega) (by omega) ht h₁ hgt
  right
  refine ⟨_,_,⟨hv,hu,h.roof.flip,by simpa only [neg_neg] using h.floor.flip⟩,?_⟩
  simp only [dual,reverse,mirror_twice]
  rw [show mirror w.m w.n (2*mirror w.m w.n z-mirror w.m w.n y) = 2*z-y
    by unfold mirror; ring]
  exact neg_lt_neg hs

end Erdos195.Span.Rapid
