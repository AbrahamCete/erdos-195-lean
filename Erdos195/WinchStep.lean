import Erdos195.WinchTable

/-!
# An unconditional turn on a mesh fixed by two anchors

Both anchors need only be known spatially. No part of the proof
refers to their relative times, or to the clock on their ray.
-/

namespace Erdos195.Winch
open Erdos195.RayMerge Erdos195.Ferry

variable {l : Lane} {A : Ray} {u v w s : ℕ}

theorem distinct (a : Function.Injective A) (e : l.n = 2)
    (b : 2 ≤ u) (c : 2 ≤ v) (d : u ≠ v) : l.row A u ≠ l.row A v := by
  apply a.ne
  rcases lt_or_gt_of_ne d with o|o
  · exact (l.site_lt (by omega) o).ne
  exact (l.site_lt (by omega) o).ne'

theorem add (e : l.n = 2) (b : 2 ≤ u) (c : 2 ≤ v) (d : 2 ≤ w)
    (h : u+w = v+v) : l.site u + l.site w = l.site v + l.site v := by
  have := congrArg (· * l.d) h
  simp only [Nat.add_mul] at this
  have := l.site_add (u := u) (by omega)
  have := l.site_add (u := v) (by omega)
  have := l.site_add (u := w) (by omega)
  omega

/-- An eligible test with one of two anchors. -/
def Test (t i : ℕ) := 2 ≤ t ∧ i ≤ 1 ∧ 2*t+i ≤ 50

theorem turn (a : Function.Injective A) (c : Clean A) (e : l.n = 2) :
    ∃ t i, Test t i ∧ Turn A (l.site t) (l.far i) := by
  by_contra! h
  refine impossible ⟨l.row A,?_,?_,?_⟩
  · intro x y
    exact distinct a e
  · intro x y z w p q r s i j
    exact c _ _ _ _ (add e p q r i) (add e q r s j)
  intro x y p q r s
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le q
  exact l.rise a (by omega) (h x i ⟨p,by omega,s⟩)

/-- Spatial parameters admitted by the iteration. The positive
quantity y+1 is the magnitude of the signed anchor. -/
structure Span (y d : ℕ) : Prop where
  pos : 0 < d
  left : 10*(y+1) ≤ 11*d
  right : d ≤ 25*(y+1)

namespace Span

variable {y d : ℕ} (p : Span y d)

def lane := Lane.mk y d 2 p.pos (by have := p.left; omega)

theorem rupture (a : Function.Injective A) (c : Clean A) :
    ∃ t i, Test t i ∧ Turn A (p.lane.site t) (p.lane.far i) :=
  turn a c rfl

theorem sites {i t : ℕ} (v : Test t i) :
    let x := p.lane.site t
    let j := p.lane.far i
    (j = y ∨ j = y+d) ∧ 3*(y+d+1) ≤ 7*x ∧ x+(y+1) ≤ 25*d ∧ 2*d ≤ x+(y+1) ∧
    y+2*d ≤ 2*j+x+1 ∧ 2*j+x+1 ≤ y+26*d ∧ d ∣ x+j+1 := by
  obtain ⟨s,w,o⟩ := v
  have e : y+1 ≤ t*d := p.lane.large s
  have f : 2*d ≤ t*d := Nat.mul_le_mul_right d s
  have g : t*d ≤ 25*d := Nat.mul_le_mul_right d (by omega)
  have b := p.left
  dsimp only [lane,Lane.site,Lane.far]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp w with rfl|rfl
  · simp only [Nat.zero_mul,Nat.add_zero]
    refine ⟨.inl trivial,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [show t*d-(y+1)+y+1 = t*d by omega]
    exact Nat.dvd_mul_left d t
  simp only [Nat.one_mul]
  have z : t*d ≤ 24*d := Nat.mul_le_mul_right d (by omega)
  refine ⟨.inr trivial,by omega,by omega,by omega,by omega,by omega,?_⟩
  rw [show t*d-(y+1)+(y+d)+1 = t*d+d by omega]
  exact Nat.dvd_add (Nat.dvd_mul_left d t) (dvd_refl _)

end Span
end Erdos195.Winch
