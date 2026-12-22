import Erdos195.TackPlan

/-! # The shifted pair keeps the same exterior point -/

namespace Erdos195.Tack
open Erdos195.Span

namespace Plot
variable {w : Plot} {u v l b d y z r : ℤ}

private theorem first_digit (h : Plan u v l b d) (hy : w.Floor (-u) y)
    (hr : w.Next (-u) (2048-2*l) r) :
    w.p y < w.p r ∧ r%d = y%d ∧ r%(2*d) ≠ y%(2*d) := by
  have he := hy.high h.y₁ (by have := h.near₂;omega)
  have hl := hy.low h.y₀ (by have := h.near₁;omega)
  have hs := w.gate h.y₁ (point_zone hy.1) (point_zone hr.point) he hr.out
  have hn : ¬w.In (2048-4*l) r := fun g =>
    (hs.trans (w.before h.y₀ (by have := h.near₁;omega) (point_zone hr.point) g)).not_ge hy.2.1
  have i₁ := hr.into h.y₁.toCap h.y₂ (by have := h.z₀.size;omega)
  have i₂ := hy.high h.y₂ (by have := h.ul;omega)
  exact ⟨hs,digit h.y₄ h.y₅ (by omega) i₁ hn i₂ hl,
    fun eq => hr.out (same h.y₁.toCap he eq)⟩

private theorem next_digit (h : Plan u v l b d) (hz : w.Roof v z)
    (he : r%d = y%d) (hn : r%(2*d) ≠ y%(2*d)) :
    ¬w.In (b+l) (z+2*(r-y)) := by
  intro hi
  have h₀ : z+2*(r-y) ≡ z [ZMOD 2*d] := by
    have hh : r ≡ y [ZMOD d] := he
    have hd := (Int.ModEq.mul_left' (c := 2) hh).sub (Int.ModEq.refl (2*y))
    rw [sub_self,← mul_sub] at hd
    exact Int.ModEq.add_left z hd |>.trans (by rw [add_zero])
  have ho := hz.low h.z₀ h.far₁
  have hx : ¬w.In b (z+2*(r-y)) := fun hh => ho (same h.z₃ hh h₀.symm)
  have hc : z+2*(r-y) ≡ z [ZMOD 4*d] :=
    digit h.z₀.toCap h.z₁.toCap rfl hi hx (hz.high h.z₁ h.far₂) ho
  have hg := hc.add (Int.ModEq.refl (2*y-z))
  rw [show z+2*(r-y)+(2*y-z) = 2*r by ring,show z+(2*y-z)=2*y by ring,
      show 4*d=2*(2*d) by ring] at hg
  exact hn (Int.ModEq.mul_left_cancel' (by decide : (2:ℤ) ≠ 0) hg)

theorem zones (hy : w.Point (-u) y) (hz : w.Point v z) (hr : w.Point (-u) r) :
    w.Zone (-2*u-v) (2*y-z) ∧ w.Zone (-3*u-2*v) (2*(2*y-z)-r) ∧
      w.Zone v (z+2*(r-y)) := by
  have hm := w.pos
  unfold Zone;unfold Point at hy hz hr
  rw [show w.axis (-2*u-v) = 2*w.axis (-u)-w.axis v by unfold axis;ring,
    show w.axis (-3*u-2*v) = 3*w.axis (-u)-2*w.axis v by unfold axis;ring,
    sub_mul,sub_mul,mul_assoc,mul_assoc,mul_assoc]
  omega

/-- At the first exterior point, the supposed escape `2y-z ≺ y`
would complete a four through a different pair of middle rows. -/
theorem shut (h : Plan u v l b d) (hy : w.Floor (-u) y) (hz : w.Roof v z) :
    ¬w.p (2*y-z) < w.p y := by
  intro escape
  obtain ⟨r,hr⟩ := w.pick h.y₁.toCap (by have := h.z₀.size;omega) (-u)
  obtain ⟨hs,he,hn⟩ := first_digit h hy hr
  obtain ⟨hx,ha,hk⟩ := zones hy.1 hz.1 hr.point
  have hl := h.ul
  have hu := h.uh
  have hv := h.vl
  have hj := hr.cross h.y₁ h.z₁ (by omega) (by have := h.reach;omega) hk (next_digit h hz he hn)
  have hzn := hz.low h.z₂ (by omega)
  have he' : ¬w.In 2048 (2*y-z) := fun g => hzn (first_half g (by omega))
  have hxr := w.after h.x (by omega) hx he'
  have hr₀ := hr.into h.y₁.toCap h.y₂ (by have := h.z₀.size;omega)
  have hr₁ : ¬w.In 1024 r := fun h' =>
    (hs.trans (w.before h.y₃ (by omega) (point_zone hr.point) h')).not_ge hy.2.1
  have hxr' : (2*y-z)%2 ≠ r%2 := fun hh => he' (first_half hr₀ hh)
  have hlh := quarter (y := 2*(2*y-z)-r) hr₀ hr₁ (by omega) (by omega)
  have hpre := w.before h.a (by have := h.a.left;omega) ha hlh
  exact w.board.free (ha.in_grid h.a.left h.a.right) (hx.in_grid h.x.left h.x.right)
    ((point_zone hr.point).in_grid h.y₁.left h.y₁.right) (hk.in_grid h.z₁.left h.z₁.right)
    (by omega) (by omega) (hpre.trans_le hxr) (escape.trans hs) hj

end Plot

end Erdos195.Tack
