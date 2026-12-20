import Erdos195.RowTurn

/-!
# Row rigidity in a linear-size window

If the preferred row changed between the offsets t and t+2, reflection
would put opposite comparison signs at two starts four-divisible apart.
Reflection and tripling force a further reversal on the same line.
-/

namespace Erdos195.Direction.Tier
open Directional

variable {R : RelationZ} {L H x M j : ℤ}

structure Core (R : RelationZ) (L H M j : ℤ) : Prop extends Tier R L H where
  large : 0 < M
  lower : L ≤ -14000*M
  upper : 14000*M ≤ H
  bit : PhaseOn R (8*M) j

namespace Core

theorem mirror (c : Core R L H M j) (hx : -M ≤ x) (hx' : x ≤ M) (hj : x%2 = j)
    {d : ℤ} (hd : 0 < d) (hu : d ≤ 6*M) (ho : d%2 = 1) :
    R x (x+d) ↔ R x (x-d) := by
  have hl := c.lower
  have hr := c.upper
  constructor
  · intro hy
    by_contra hn
    have hh : Jump R (x-d) d := by
      unfold Jump
      rw [sub_add_cancel,show x-d+2*d = x+d by omega]
      exact ⟨(c.total (by omega : x ≠ x-d)).resolve_left hn,hy⟩
    have := c.bit.2.2 _ _ (by omega) (by omega) hd (by omega) ho hh
    omega
  · intro hy
    have hz := c.either (a := x-d) (by omega) hd (by omega) (by omega)
    rw [sub_add_cancel,show x-d+2*d = x+d by omega] at hz
    exact hz.resolve_left (c.asymm hy)

theorem triple (c : Core R L H M j) (hx : -M ≤ x) (hx' : x ≤ M) (hj : x%2 = j)
    {d : ℤ} (hd : 0 < d) (hu : d ≤ 2*M) (ho : d%2 = 1) :
    R x (x+3*d) ↔ R x (x+d) := by
  have hl := c.lower
  have hr := c.upper
  refine ⟨fun hy => ?_,c.stretch hd (by omega) (by omega) (by omega)⟩
  by_contra hn
  have hm := (c.mirror hx hx' hj (d := 3*d) (by omega) (by omega) (by omega)).mp hy
  have hk := (c.total (by omega : x ≠ x-d)).resolve_left
    (mt (c.mirror hx hx' hj hd (by omega) ho).mpr hn)
  have hz := c.stretch_left (a := x-d) hd (by omega) (by omega) (by omega) (by simpa using hk)
  rw [show x-d-2*d = x-3*d by omega,sub_add_cancel] at hz
  exact c.asymm hm hz

theorem adjacent (c : Core R L H M j) (hx : -M ≤ x) (hx' : x ≤ M) (hj : x%2 = j)
    {t : ℤ} (ht : 0 < t) (hu : t+2 ≤ 2*M) (ho : t%2 = 1) :
    R x (x+t) ↔ R x (x+t+2) := by
  have hl := c.lower
  have hr := c.upper
  have ha := c.alone (B := 8*M) (by omega) (by omega)
  have m₀ := c.mirror hx hx' hj ht (by omega) ho
  have m₁ := c.mirror hx hx' hj (d := t+2) (by omega) (by omega) (by omega)
  have s₀ := c.triple hx hx' hj ht (by omega) ho
  have s₁ := c.triple hx hx' hj (d := t+2) (by omega) hu (by omega)
  have b₀ := c.mirror hx hx' hj (d := 3*t) (by omega) (by omega) (by omega)
  have b₁ := c.mirror hx hx' hj (d := 3*(t+2)) (by omega) (by omega) (by omega)
  rw [show x+(t+2) = x+t+2 by omega] at m₁ s₁
  rw [show x-(t+2) = x-t-2 by omega] at m₁
  have flip {z : ℤ} (hn : ¬R x z) (hne : x ≠ z) : R z x :=
    (c.total hne).resolve_left hn
  constructor
  · intro h₀
    by_contra hn
    have hl₁ : R (x-t-2) (x-t-2+2) := by
      rw [sub_add_cancel]
      exact c.trans (flip (mt m₁.mpr hn) (by omega)) (m₀.mp h₀)
    have hn₁ := c.asymm (c.trans (flip hn (by omega)) h₀)
    have hf := c.asymm (c.trans (flip (mt s₁.mp hn) (by omega)) (s₀.mpr h₀))
    have hg : ¬ R (x+3*t+4) (x+3*t+4+2) := by
      intro hy
      have hh := c.stretch_left (d := 2) (by decide) (by decide) (by omega) (by omega) hy
      apply hf
      rwa [show x+3*t+4-2*2 = x+3*t by omega,show x+3*t+4+2 = x+3*(t+2) by omega] at hh
    have hw := (c.either (a := x+3*t+2) (by omega) (by decide : (0:ℤ) < 2) (by decide)
      (by omega)).resolve_right (by
        rw [show x+3*t+2+2 = x+3*t+4 by omega, show x+3*t+2+2*2 = x+3*t+4+2 by omega]
        exact hg)
    exact c.zig (by omega) (by omega) ha (by omega)
      (x := x-t-2) (y := x+t) (z := x+3*t+2) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun he => hn₁ (he.mp hl₁)) (fun he => hn₁ (he.mpr hw))
  · intro h₁
    by_contra hn
    have hu₁ := c.trans (flip hn (by omega)) h₁
    have hn₁ : ¬R (x-t-2) (x-t-2+2) := by
      rw [sub_add_cancel]
      exact c.asymm (c.trans (flip (mt m₀.mpr hn) (by omega)) (m₁.mp h₁))
    have hf := c.asymm (c.trans (flip (mt (b₀.symm.trans s₀).mp hn) (by omega))
      (b₁.mp (s₁.mpr h₁)))
    have hg : ¬R (x-3*t-6) (x-3*t-6+2) := by
      intro hy
      have hh := c.stretch (d := 2) (by decide) (by decide) (by omega) (by omega) hy
      apply hf
      rwa [show x-3*t-6+3*2 = x-3*t by omega,show x-3*t-6 = x-3*(t+2) by omega] at hh
    have hw := (c.either (a := x-3*t-6) (by omega) (by decide : (0:ℤ) < 2) (by decide)
      (by omega)).resolve_left hg
    have hh : R (x-3*t-6+2) (x-3*t-6+2+2) := by
      rwa [show x-3*t-6+2+2 = x-3*t-6+2*2 by omega]
    exact c.zig (by omega) (by omega) ha (by omega)
      (x := x-3*t-6+2) (y := x-t-2) (z := x+t) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun he => hn₁ (he.mp hh)) (fun he => hn₁ (he.mpr hu₁))

end Core
end Erdos195.Direction.Tier
