import Erdos195.ChordHop

/-!
# A one-unit error at just one endpoint

`Tilt D` means that the first two gaps are equal, of magnitude at most
`D`, and the third differs by at most one. Reversal allows the exceptional
gap at either end. Adjacent equal points are expressly excluded.
-/

namespace Erdos195.Endpoint
open Chord

def Tilt (D x y z w : ℤ) := x ≠ y ∧ z ≠ w ∧ |y-x| ≤ D ∧
  x+z = y+y ∧ |y+w-z-z| ≤ 1

def Shape (D x y z w : ℤ) := Tilt D x y z w ∨ Tilt D w z y x

def Rise (p : Ranking) (x y z w : ℤ) :=
  p x < p y ∧ p y < p z ∧ p z < p w

def Hit (p : Ranking) (L U D : ℤ) :=
  ∃ x y z w : ℤ, Band L U x ∧ Band L U y ∧ Band L U z ∧ Band L U w ∧
    Shape D x y z w ∧ Rise p x y z w

def Tested (x y z w : ℤ) := Band (-23) 23 x ∧ Band (-23) 23 y ∧
  Band (-23) 23 z ∧ Band (-23) 23 w ∧ Shape 5 x y z w

instance (x y z w : ℤ) : Decidable (Tested x y z w) := by
  unfold Tested Shape Tilt Band
  infer_instance

structure Frame where
  p : Ranking
  inj : Function.Injective p
  center : p (-1) < p 0 ∧ p 0 < p 1
  clean : ¬ Hit p (-23) 23 5

namespace Frame
variable (f : Frame)

def L (x y : ℤ) : Prop := f.p x ≤ f.p y

theorem rev {x y : ℤ} (h : f.L x y → False) : f.L y x := le_of_not_ge h

theorem left (h : f.L 0 (-1)) : False := not_le.mpr f.center.1 h

theorem right (h : f.L 1 0) : False := not_le.mpr f.center.2 h

theorem cycle (x y z : ℤ) (h : x ≠ y) : f.L x y → f.L y z → f.L z x → False :=
  fun hab hbc hca => h (f.inj (le_antisymm hab (le_trans hbc hca)))

theorem tile (x y z w : ℤ) (h : Tested x y z w) :
    f.L x y → f.L y z → f.L z w → False := by
  intro hxy hyz hzw
  obtain ⟨hx,hy,hz,hw,ht⟩ := h
  refine f.clean ⟨x,y,z,w,hx,hy,hz,hw,ht,
    lt_of_le_of_ne hxy (f.inj.ne ?_), lt_of_le_of_ne hyz (f.inj.ne ?_),
    lt_of_le_of_ne hzw (f.inj.ne ?_)⟩
  all_goals unfold Shape Tilt at ht; omega

end Frame
end Erdos195.Endpoint
