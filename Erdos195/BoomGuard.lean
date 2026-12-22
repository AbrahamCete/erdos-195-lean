import Erdos195.BoomReach

/-! # A positive comparison propagates through a whole cone at three -/

namespace Erdos195.Boom
open Erdos195.Keel Erdos195.Mast

def Near (K x y : ℕ) := 0 < x ∧ y < 3*x ∧ K*(3*x-y) < x

def Safe (K H : ℕ) (r : ℕ → ℕ → Prop) :=
  ∀ {x y : ℕ}, Near K x y → y ≤ H → r x y

structure Fence (M H : ℕ) (r : ℕ → ℕ → Prop) : Prop where
  pos : 0 < M
  chart : Chart r
  close : Safe M H r
  far : ∀ {x y}, 0 < x → M*x ≤ y → y ≤ H → r x y

/-- An edge on a doubling ladder whose vertex is a unit to the right of zero. -/
def High (r : ℕ → ℕ → Prop) (t : ℕ) := r (1+t) (1+2*t)

variable {M H t u e : ℕ} {r : ℕ → ℕ → Prop}

theorem Fence.fall (f : Fence M H r) (ht : M ≤ t) (cap : 1+t ≤ H) (q : High r t) :
    r (1+3*t) (1+2*t) := by
  have p := f.pos
  have e := f.far (show 0<1 by decide) (y := 1+t) (by omega) cap
  apply (f.chart.total (show 1+2*t ≠ 1+3*t by omega)).resolve_left
  intro v
  exact f.chart.safe (by omega) (by omega) (by omega) e q v

/-- Shift the old anchor by twice the desired decrement. The old drop
gives the new rise, via a second four and two below-three comparisons. -/
theorem Fence.carry (f : Fence M H r) (debt : 8*M*(e+1) ≤ t)
    (link : u+e=3*t) (cap : 1+2*u ≤ H) (q : High r t) : High r u := by
  have p := f.pos
  have d := Nat.le_mul_of_pos_left (e+1) p
  rw [mul_assoc,mul_add M,mul_one] at debt
  rw [mul_add,mul_one] at d
  have w := f.fall (by omega) (by omega) q
  have old := f.far (show 0 < 1+2*e by omega) (y := 1+t+e)
    (by rw [mul_add,mul_one,mul_left_comm];omega) (by omega)
  have short : r (1+t+e) (1+3*t) := by
    refine f.close ⟨by omega,by omega,?_⟩ (by omega)
    rw [show 3*(1+t+e)-(1+3*t)=2+3*e by omega,mul_add,mul_left_comm M 3]
    omega
  have long : r (1+2*t) (1+2*u) := by
    refine f.close ⟨by omega,by omega,?_⟩ cap
    rw [show 3*(1+2*t)-(1+2*u)=2+2*e by omega,mul_add,mul_left_comm M 2]
    omega
  refine f.chart.trans ?_ long
  apply (f.chart.total (show 1+2*t ≠ 1+u by omega)).resolve_left
  intro v
  exact f.chart.safe (by omega) (by omega) (by omega) old (f.chart.trans short w) v

end Erdos195.Boom
