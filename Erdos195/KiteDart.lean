import Erdos195.KiteKnot
import Erdos195.KiteBand

/-! # A missed target produces a fully paid shot -/

namespace Erdos195.Kite

variable {σ S T s D k G E P i j e f w : ℤ} {q : Ranking}

/-- A missed mark just beyond the propagated interval is still well
inside the clipping range. -/
theorem Track.target (h : Track σ T s q) (b : Band σ s D k q)
    (p : Price S T D G E P) (r : s ≤ S) (l : 0 ≤ i) (u : i < E) :
    Limit S D (s*(3*D)+σ*(3*k+i)) := by
  obtain ⟨a,c,_⟩ := h.bounds p.funds.1 b
  have g : s*D ≤ S*D := mul_le_mul_of_nonneg_right r (by have := p.funds.1;omega)
  have z : E ≤ D := le_trans p.limit.1 p.limit.2.2
  have y : D ≤ S*D := by have := p.size;have := p.funds.1;nlinarith
  have t := h.tall
  have d := p.funds.1
  unfold Limit
  rcases h.side with rfl|rfl <;> constructor <;> nlinarith

theorem Pass.aim (p : Price S T D G E P) (h : Side σ)
    (c : Pass σ S E P (s*(3*D)+σ*(3*k+i)) e f)
    (a : 0 ≤ i) (u : i < E) (d : D ≤ k) :
    ∃ j : ℤ, 0 ≤ j ∧ j < k ∧ s*(3*D)+σ*(3*k+i) = 3*(s*D+σ*j)+σ*e := by
  have v := c.low
  have w := le_trans c.high p.limit.2.2
  have x := c.digit
  have l : e%3 = i%3 := by
    rcases h with rfl|rfl <;>
      rw [show s*(3*D) = 3*(s*D) by ring] at x <;> omega
  refine ⟨k-(e-i)/3,by omega,by omega,?_⟩
  have z : e-i=3*((e-i)/3) := by omega
  linear_combination -σ*z

/-- All four sites, with the first two comparisons taken in the same
clock. The mixed interpretation will be by the rectangle criterion. -/
def Dart (σ : ℤ) (q : Ranking) (t e f : ℤ) :=
  q (bill σ (face σ e f)) < q (t-σ*e) ∧ Shot σ q t e

theorem Pass.paid (p : Price S T D G E P) (h : Gate σ T q)
    (c : Pass σ S E P (3*j+σ*e) e f) (b : E ≤ f) :
    q (bill σ (face σ e f)) < q (j-σ*e) := by
  have o := c.error
  let a := bill σ (face σ e f)
  have m : T ≤ a := by
    have z := c.low
    have := p.large
    have := p.base
    dsimp [a,bill,face]
    split <;> omega
  change 0 ≤ σ*((3*j+σ*e)-4*σ*e-3*P*a) ∧
    σ*((3*j+σ*e)-4*σ*e-3*P*a) ≤ 18*P at o
  apply h.rung m p.pos p.pow
  · rcases h.side with rfl|rfl <;> nlinarith
  rcases h.side with rfl|rfl <;> nlinarith

theorem Track.dart (h : Track σ T s q) (b : Band σ s D k q)
    (p : Price S T D G E P) (r : s ≤ S) (win : Window σ T S D G q)
    (a : 0 ≤ i) (u : i < E)
    (c : Pass σ S E P (s*(3*D)+σ*(3*k+i)) e f) (v : E ≤ f)
    (m : ¬ Mark q (s*(3*D)+σ*(3*k+i))) : ∃ t, Dart σ q t e f ∧ e < t ∧ T ≤ t-σ*e := by
  obtain ⟨j,l,rj,x⟩ := Pass.aim p h.side c a u b.size
  rw [x] at c m
  have y := h.inner p.funds.1 b l rj.le
  have z := h.tall
  have w := le_trans c.high p.limit.2.2
  have g : 0 ≤ e := le_trans p.funds.2.le c.low
  have o : s*D+σ*j ≤ 3*S*D := by
    have d := (h.bounds p.funds.1 b).2.1
    have w := mul_le_mul_of_nonneg_right r (show 0 ≤ D by have := p.funds.1;omega)
    have h' := p.size
    rcases h.side with rfl|rfl <;> nlinarith
  have k := win.arch h.side (by omega) y o g w (by
    have := p.limit.2.1
    have := c.high
    omega)
  exact ⟨_,⟨Pass.paid p h.toGate c v,by
    by_contra! no
    apply m
    exact h.slide (by have := p.funds.1;omega) (b.run j l rj) k no⟩,
    by omega,by rcases h.side with rfl|rfl <;> omega⟩

end Erdos195.Kite
