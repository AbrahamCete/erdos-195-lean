import Erdos195.SprocketModel

/-!
# Five orientation tests for a common dyadic step class

A positive signed class asks for a turn to the left of the old
triple, a negative class for one to its right. The actual signed
step is the class times an odd positive integer.
-/

namespace Erdos195.Torque
open Sprocket

abbrev Shape (i h v : ℤ) (n : ℕ) :=
  i.natAbs ≤ 1 ∧ i.natAbs+2 ≤ h.natAbs ∧ h.natAbs ≤ 26 ∧ h = v*(2*(n:ℤ)+1)

def Safe (f : Frame) : Prop :=
  ∀ a b c d, Quad a b c d 54 → f.L a b → f.L b c → f.L c d → False

def Blank (f : Frame) (classes : List ℤ) : Prop :=
  ∀ i h v n a b d, (v ∈ classes ∧ Shape i h v n ∧ a = i-2*h ∧ b = i-h ∧ d = i+h) →
    f.L a b → f.L 64 b → f.L 64 d → False

/-- Output a switch on the correct side when the split is between
the −1 and 0 positions. -/
def Shut (f : Frame) : Prop :=
  ∀ i h a b d : ℤ, (i.natAbs ≤ 1 ∧ i.natAbs+2 ≤ h.natAbs ∧ h.natAbs ≤ 16 ∧
    (0 ≤ i ↔ 0 < h) ∧ a = i-2*h ∧ b = i-h ∧ d = i+h) →
    f.L a b → f.L 64 b → f.L 64 d → False

/-- The polarities left to consider once the odd class has been
oriented. Negating the coordinates handles the other five cases. -/
def panels : List (List ℤ) :=
  [[1,2,4], [-4,1,2], [-2,1,4], [-4,-2,1,8], [-8,-4,-2,1]]

end Erdos195.Torque
