import Erdos195.Hinge

/-!
# An eightfold-scale obstruction with arithmetic control

Only progressions whose last two entries are in the exterior are used.
The signed mesh multiplier is restricted to [-60,76]. The positions
need not be consecutive integers in the ambient ranking.
-/

namespace Erdos195.Hinge.Octave

def Probe (i j k l : ℕ) : Prop :=
  i < 267 ∧ l < 267 ∧ i ≠ j ∧ i+k = j+j ∧ j+l = k+k ∧
  77 ≤ k ∧ 77 ≤ l ∧ i ≤ j+60 ∧ j ≤ i+76

instance (i j k l : ℕ) : Decidable (Probe i j k l) := by
  unfold Probe
  infer_instance

structure Frame where
  p : ℕ → ℤ
  inj : ∀ i j, i < 267 → j < 267 → p i = p j → i = j
  block : ∀ i j, j < 267 → First 18 59 i j → p i < p j
  free : ∀ i j k l, Probe i j k l → p i < p j → p j < p k → p k < p l → False

namespace Frame

variable (f : Frame)

def L (x y : ℕ) : Prop := f.p x ≤ f.p y

theorem rev {x y : ℕ} (h : f.L x y → False) : f.L y x := le_of_not_ge h

theorem cycle (x y z : ℕ) (h : x < 267 ∧ y < 267 ∧ x ≠ y) :
    f.L x y → f.L y z → f.L z x → False :=
  fun hab hbc hca => h.2.2 (f.inj _ _ h.1 h.2.1 (le_antisymm hab (le_trans hbc hca)))

theorem seam (x y : ℕ) (h : y < 267 ∧ First 18 59 x y) : f.L x y :=
  (f.block x y h.1 h.2).le

theorem walk (x y z w : ℕ) (h : Probe x y z w) :
    f.L x y → f.L y z → f.L z w → False := by
  intro hxy hyz hzw
  refine f.free x y z w h
    (lt_of_le_of_ne hxy ?_) (lt_of_le_of_ne hyz ?_) (lt_of_le_of_ne hzw ?_)
  all_goals
    intro he
    unfold Probe at h
    have := f.inj _ _ (by omega) (by omega) he
    omega

end Frame

end Erdos195.Hinge.Octave
