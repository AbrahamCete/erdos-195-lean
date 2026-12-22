import Erdos195.SparDebt

/-! # A nested pair of opposing shots with the required rank inequalities -/

namespace Erdos195.Spar
open Erdos195.Keel Erdos195.Mast Erdos195.Boom

/-- The order on r is the outward order on the first ray, and similarly
for s on the other. The four gap conditions are deliberately spatial. -/
structure Nest (K H : ℕ) (r s : ℕ → ℕ → Prop) (x y u v : ℕ) : Prop where
  outer : Shot K H r x y
  inner : Shot K H s v u
  below : K*y ≤ u
  above : K*(v+2*(v+u)) ≤ x
  one : r u x
  two : s y v

variable {K M H V d x y u v : ℕ} {r s : ℕ → ℕ → Prop}

theorem Nest.map (n : Nest M V (scale r d) (scale s d) x y u v) (hd : 0 < d)
    (b : V*d ≤ H) (k : K ≤ M) : Nest K H r s (x*d) (y*d) (u*d) (v*d) := by
  refine ⟨n.outer.map hd b k,n.inner.map hd b k,?_,?_,n.one,n.two⟩
  · rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ k).trans n.below)
  have := Nat.mul_le_mul_right d ((Nat.mul_le_mul_right _ k).trans n.above)
  simpa only [add_mul,mul_assoc] using this

theorem nested (R : ℕ) (p : 0 < R) :
    ∃ H : ℕ, 0 < H ∧ ∀ {r s : ℕ → ℕ → Prop},
      Track r → Track s → Safe R H r → Safe R H s → Sorted R H r → Sorted R H s →
      ∃ x y u v : ℕ, Nest R H r s x y u v := by
  obtain ⟨V,hv,b⟩ := debt R p
  let M := R+R*(V*R)
  have ge : R ≤ M := Nat.le_add_right ..
  obtain ⟨H,hp,a⟩ := debt M (by omega)
  refine ⟨H,hp,?_⟩
  intro r s hr hs ar as br bs
  obtain ⟨x,y,c⟩ := a hr (fun e h => ar (e.mono ge) h)
    (fun p u h => br p ((Nat.mul_le_mul_right _ ge).trans u) h)
  let d := R*y
  have hd : 0 < d := Nat.mul_pos p c.pos
  have wide : R*(V*d) ≤ x := by
    refine le_trans ?_ c.wide
    calc
      _ = R*(V*R)*y := by unfold d;ring
      _ ≤ _ := Nat.mul_le_mul_right y (Nat.le_add_left _ _)
  have cap := c.cap
  have t := Nat.le_mul_of_pos_left (V*d) p
  have len : V*d ≤ H := by omega
  obtain ⟨v,u,g⟩ := b (scale_order hs hd) (as.zoom hd len le_rfl) (bs.zoom hd len le_rfl)
  have w : Shot R H s (v*d) (u*d) := g.map hd len le_rfl
  have top : R*(v*d+2*(v*d+u*d)) ≤ x := by
    refine le_trans (Nat.mul_le_mul_left R ?_) wide
    simpa only [add_mul,mul_assoc] using Nat.mul_le_mul_right d g.cap
  have low : R*y ≤ u*d := Nat.le_mul_of_pos_left _ g.pos
  have bc := w.cap
  have mv := (Nat.le_mul_of_pos_left _ p).trans w.wide
  refine ⟨x,y,u*d,v*d,⟨c.pos,(Nat.mul_le_mul_right _ ge).trans c.wide,c.cap,c.fired⟩,
    w,low,top,br w.pos ((Nat.mul_le_mul_left _ (by omega)).trans top) (by omega),
    bs c.pos (low.trans mv) (by omega)⟩

end Erdos195.Spar
