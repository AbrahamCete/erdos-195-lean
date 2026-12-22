import Erdos195.SpanAim

/-! # Two left rescues cannot request opposite halves of one axis -/

namespace Erdos195.Span.Rapid

variable {w : Rapid} {u v y z x d b l : ℤ}

theorem Aim.guard (h : w.Aim u v y z) (hc : w.p (2*y-z) < w.p y)
    (ht : Tile b l d) (hs : Tile (b+l) l d) (hg : Visits v b l)
    (hb : 0 ≤ b) (hd : w.In (b+l) l (2*y-x))
    (hf : w.axis (-2*u-v)*w.m-w.m ≤ x) (hg' : x < w.axis (-2*u-v)*w.m+2*w.m)
    (he : x%d ≠ (2*y-z)%d) (ho : w.p x < w.p (2*y-z)) : False := by
  obtain ⟨r,hr,hr',he',hh⟩ := target h.left h.right h.floor ht hs hg hd
  obtain ⟨ha,hx,h₀,hz⟩ := h.geometry hr hr'
  have hu := h.left
  have hv := h.right
  unfold Band at hu hv
  have h₁ : Visits (-2*u-v) (-2048) 2048 := by constructor <;> omega
  have h₂ : Visits (-3*u-2*v) (-1024) 1024 := by constructor <;> omega
  have htop : w.In 0 2048 r := by
    have := ht.pos
    have := hs.high
    exact ((hd.iff_mod hs).mpr he').cover hs top (by omega) (by omega)
  obtain ⟨ha',hx'⟩ := h.anchor htop
  have old := early_of_gap ha' next quarter h₂ (by decide) ha
  have far := late_of_gap hx' bottom top h₁ (by decide) hx
  have hm := w.pos
  have hf' : w.Zone (-2*u-v) x := by unfold Zone; omega
  have hj : w.Zone (-2*u-v) (2*y-z) := by have := h.base; unfold Zone; omega
  have hk : (2*y-r)%d = x%d := by
    have hrq : r ≡ 2*y-x [ZMOD d] := he'
    have hq := (Int.ModEq.refl (n := d) (2*y)).sub hrq
    rwa [sub_sub_cancel] at hq
  have hl := w.board.glide (w.clear_axis h₁.low h₁.high) le_rfl (by omega)
    (w.mesh ht) ht.bound (hf'.close h₁.low h₁.high) (hj.close h₁.low h₁.high)
    (hx.close h₁.low h₁.high) (hj.close h₁.low h₁.high) (h₀.trans hf) le_rfl hk rfl he ho
  exact w.board.free (ha.in_grid h₂.low h₂.high) (hx.in_grid h₁.low h₁.high)
    ((point_zone h.floor.1).in_grid (by omega) (by omega)) (hz.in_grid hg.low hg.high)
    (by omega) (by omega) (lt_of_lt_of_le old far) (hl.trans hc) hh

/-- Two points in one counter interval, but in opposite halves. -/
def Split (b l a c : ℤ) := (b < a ∧ a < b+l ∧ b+l < c ∧ c < b+2*l) ∨
  (b < c ∧ c < b+l ∧ b+l < a ∧ a < b+2*l)

theorem Aim.ban {u' v' y' z' : ℤ}
    (h : w.Aim u v y z) (h' : w.Aim u' v' y' z')
    (hc : w.p (2*y-z) < w.p y) (hs : 2*u+v = 2*u'+v')
    (ht : Tile b l (2*d)) (hj : Tile (b+l) l (2*d)) (hk : Tile b (2*l) d)
    (hv : Visits v b l) (hb : 0 ≤ b)
    (he : (2*y'-z')%d = (2*y-z)%d)
    (hn : (2*y'-z')%(2*d) ≠ (2*y-z)%(2*d))
    (ho : w.p (2*y'-z') < w.p (2*y-z)) : False := by
  have hz := h.roof.locate ht hv
  have hq : w.In (b+l) l (2*y-(2*y'-z')) := by
    apply hz.sibling ht hj hk (by omega)
    · have hq := (Int.ModEq.refl (n := d) (2*y)).sub
        (show 2*y'-z' ≡ 2*y-z [ZMOD d] from he)
      rwa [sub_sub_cancel] at hq
    · intro he'
      have hq := (Int.ModEq.refl (n := 2*d) (2*y)).sub
        (show 2*y-(2*y'-z') ≡ z [ZMOD 2*d] from he')
      rw [sub_sub_cancel] at hq
      exact hn hq
  have hh := h'.base
  rw [show -2*u'-v' = -2*u-v by omega] at hh
  exact h.guard hc ht hj hv hb hq hh.1 hh.2 hn ho

end Erdos195.Span.Rapid
