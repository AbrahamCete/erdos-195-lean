import Erdos195.SpanTarget

/-! # The short backstep from the two middle entries -/

namespace Erdos195.Span

theorem bottom : Tile (-2048) 2048 2 :=
  ⟨by decide,by decide,by decide,by decide,⟨1,by decide⟩,by decide⟩

theorem top : Tile 0 2048 2 :=
  ⟨by decide,by decide,by decide,by decide,⟨1,by decide⟩,by decide⟩

theorem quarter : Tile (-2048) 1024 4 :=
  ⟨by decide,by decide,by decide,by decide,⟨2,by decide⟩,by decide⟩

theorem next : Tile (-1024) 1024 4 :=
  ⟨by decide,by decide,by decide,by decide,⟨2,by decide⟩,by decide⟩

namespace Rapid

variable {w : Rapid} {b d l u v y z x a : ℤ}

structure Aim (w : Rapid) (u v y z : ℤ) : Prop where
  left : Band u
  right : Band v
  floor : w.Floor (-u) y
  roof : w.Roof v z

/-- Left-hand rescue of the middle descent. -/
def Escape (w : Rapid) (u v : ℤ) :=
  ∃ y z, w.Aim u v y z ∧ w.p (2*y-z) < w.p y

theorem aim (w : Rapid) (hu : Band u) (hv : Band v) : ∃ y z, w.Aim u v y z := by
  obtain ⟨y,hy⟩ := w.floor_exists bottom (a := -u) (by unfold Band at *; constructor <;> omega)
  obtain ⟨z,hz⟩ := w.roof_exists top (a := v) (by unfold Band at *; constructor <;> omega)
  exact ⟨y,z,hu,hv,hy,hz⟩

theorem origin (w : Rapid) (u v : ℤ) :
    w.axis (-2*u-v)*w.m = 2*(w.axis (-u)*w.m) - w.axis v*w.m := by unfold axis; ring

theorem Aim.base (h : w.Aim u v y z) :
    w.axis (-2*u-v)*w.m-w.m ≤ 2*y-z ∧ 2*y-z < w.axis (-2*u-v)*w.m+2*w.m := by
  have ha := h.floor.1
  have hb := h.roof.1
  unfold Point at ha hb
  rw [origin]; omega

theorem Aim.in_grid (h : w.Aim u v y z) : Inside w.m w.n (2*y-z) := by
  have := h.base
  have := w.pos
  have ha := h.left
  have hb := h.right
  unfold Band at ha hb
  exact Zone.in_grid (a := -2*u-v) (by unfold Zone; omega) (by omega) (by omega)

theorem Aim.backward (h : w.Aim u v y z) :
    Inside w.m w.n (2*z-y) := by
  have ha := h.floor.1
  have hb := h.roof.1
  have hu := h.left
  have hv := h.right
  have := w.pos
  unfold Band at hu hv
  unfold Point at ha hb
  apply Zone.in_grid (a := 2*v+u) _ (by omega) (by omega)
  unfold Zone
  rw [show w.axis (2*v+u)*w.m = 2*(w.axis v*w.m) - w.axis (-u)*w.m by unfold axis; ring]
  omega

theorem Aim.geometry (h : w.Aim u v y z)
    (hx : (w.axis v+8)*w.m ≤ x) (hx' : x < (w.axis v+8)*w.m+w.m) :
    w.Zone (-3*u-2*v) (3*y-2*x) ∧ w.Zone (-2*u-v) (2*y-x) ∧
    2*y-x ≤ w.axis (-2*u-v)*w.m-w.m ∧ w.Zone v x := by
  have ha := h.floor.1
  have := w.pos
  unfold Point at ha
  unfold Zone
  rw [add_mul] at hx hx'
  rw [origin,show w.axis (-3*u-2*v)*w.m = 3*(w.axis (-u)*w.m)-2*(w.axis v*w.m)
    by unfold axis; ring]
  omega

theorem Aim.anchor (h : w.Aim u v y z) (hx : w.In 0 2048 x) :
    w.In (-2048) 1024 (3*y-2*x) ∧ w.In 0 2048 (2*y-x) := by
  have hu := h.left
  unfold Band at hu
  have hy := h.floor.locate next (by constructor <;> omega)
  have he := (h.floor.locate bottom (by constructor <;> omega)).separate hx bottom top (by decide)
  refine ⟨hy.sibling (d := 2) next quarter bottom (by decide) (by omega) (by omega),
    (hx.iff_mod top).mpr (by omega)⟩

end Rapid
end Erdos195.Span
