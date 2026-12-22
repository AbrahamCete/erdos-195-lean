import Erdos195.RayDemands

/-!
# Shared coordinates for mixed demands on a short strip

An exterior anchor y is the signed point −1−y. Measure distances
from it in units of d. Test sites are on the other ray.
-/

namespace Erdos195.Ferry
open Erdos195.RayMerge

/-- A direct 1+3 demand from x to y, independent of the order on B. -/
def Shot (A : Ray) (x y : ℕ) : Prop :=
  A x < A (2*x+y+1) ∧ A (2*x+y+1) < A (3*x+2*y+2)

/-- The first comparison needed for the opposing 2+2 demand. -/
def Turn (A : Ray) (x y : ℕ) : Prop := A (2*x+y+1) < A x

/-- A genuine 2+2 demand from y on B to x on A. -/
def Push (B A : Ray) (y x : ℕ) : Prop :=
  B y < B (2*y+x+1) ∧ Turn A x y

variable {A B : Ray} {x y : ℕ}

theorem Shot.ahead (h : Shot A x y) (B : Ray) : Ahead A B x y := by
  apply Or.inl
  rwa [show x+(x+y+1) = 2*x+y+1 by omega, show x+2*(x+y+1) = 3*x+2*y+2 by omega]

theorem Push.ahead (h : Push B A y x) : Ahead B A y x := by
  apply Or.inr
  apply Or.inl
  rwa [show y+(y+x+1) = 2*y+x+1 by omega, show x+(y+x+1) = 2*x+y+1 by omega]

structure Lane where
  y : ℕ
  d : ℕ
  n : ℕ
  pos : 0 < d
  edge : y+1 ≤ n*d

namespace Lane

variable (l : Lane) {u v w e f : ℕ}

def site (u : ℕ) : ℕ := u*l.d-(l.y+1)
def far (f : ℕ) : ℕ := l.y+f*l.d
def near (e : ℕ) : ℕ := l.y-e*l.d
def row (A : Ray) : Ray := fun s => A (l.site s)

def Band (u : ℕ) : Prop := l.n ≤ u ∧ u ≤ 6*l.n

theorem large (a : l.n ≤ u) : l.y+1 ≤ u*l.d :=
  l.edge.trans (Nat.mul_le_mul_right _ a)

theorem site_add (a : l.n ≤ u) : l.site u + (l.y+1) = u*l.d :=
  Nat.sub_add_cancel (l.large a)

theorem site_lt (a : l.n ≤ u) (b : u < v) : l.site u < l.site v := by
  have := Nat.mul_lt_mul_of_pos_right b l.pos
  have := l.large a
  unfold site
  omega

theorem site_grid (a : l.n ≤ u) :
    l.site u + l.site (u+2*w) = l.site (u+w) + l.site (u+w) := by
  have v := l.large a
  unfold site
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  omega

theorem site_next (a : l.n ≤ u) :
    l.site (2*u+f) = 2*l.site u + l.far f + 1 := by
  have v := l.large a
  unfold site far
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem site_last (a : l.n ≤ u) :
    l.site (3*u+2*f) = 3*l.site u + 2*l.far f + 2 := by
  have v := l.large a
  unfold site far
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  omega

theorem site_past (a : l.n ≤ u) (k : e*l.d ≤ l.y) :
    l.site (2*u-e) = 2*l.site u + l.near e + 1 := by
  have v := l.large a
  unfold site near
  rw [Nat.sub_mul, Nat.mul_assoc]
  omega

theorem site_end (a : l.n ≤ u) (k : e*l.d ≤ l.y) :
    l.site (3*u-2*e) = 3*l.site u + 2*l.near e + 2 := by
  have v := l.large a
  unfold site near
  rw [Nat.sub_mul, Nat.mul_assoc, Nat.mul_assoc]
  omega

theorem mirror (a : l.n ≤ u) :
    2*l.far f+l.site u+1 = l.y + (u+2*f)*l.d := by
  have v := l.large a
  unfold site far
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem rise (a : Function.Injective A) (b : l.n ≤ u)
    (h : ¬Turn A (l.site u) (l.far f)) : l.row A u < l.row A (2*u+f) := by
  unfold row
  rw [l.site_next b]
  exact lt_of_le_of_ne (le_of_not_gt h) (a.ne (by omega))

theorem stop (a : Function.Injective A) (b : l.n ≤ u)
    (h : ¬Turn A (l.site u) (l.far f)) (k : ¬Shot A (l.site u) (l.far f)) :
    l.row A (3*u+2*f) < l.row A (2*u+f) := by
  have v := l.rise a b h
  unfold row at v ⊢
  rw [l.site_next b] at v
  rw [l.site_last b,l.site_next b]
  exact lt_of_le_of_ne (le_of_not_gt (fun z => k ⟨v,z⟩)) (a.ne (by omega))

end Lane
end Erdos195.Ferry
