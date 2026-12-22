import Erdos195.TorqueGate
import Erdos195.SprocketBoard

/-!
# Reading a switch as an actual mixed demand

A beam records a cut, an old signed source and a signed step. At
every seam strictly separating source and target the two off-seam
comparisons witness the 2+2 clause of Ahead. Both target and mirror
are above the prescribed cut.
-/

namespace Erdos195.Torque
open RayMerge Ferry Sprocket Beacon

structure Beam (p : Ranking) (T : ℕ) (u H : ℤ) : Prop where
  old : p u ≤ T
  fresh : T < p (u-H)
  mirror : T < p (u+H)
  earlier : p (u-2*H) < p (u-H)

structure Through (A B : Ray) (T j x : ℕ) : Prop where
  old : A j ≤ T
  fresh : T < B x
  mirror : T < A (2*j+x+1)
  push : Push A B j x

variable {p : Ranking} {T g r d : ℕ} {u H y i h : ℤ} {A B : Ray} {j x : ℕ}

theorem Through.ahead (a : Through A B T j x) : Ahead A B j x := a.push.ahead

theorem Beam.positive (a : Beam p T u H) (l : 0 ≤ u) (k : u-H < 0) :
    Through (right p) (left p) T u.toNat (-1-(u-H)).toNat := by
  let j := u.toNat
  let x := (-1-(u-H)).toNat
  have m : right p j ≤ T := by
    unfold right j
    rw [Int.toNat_of_nonneg l]
    exact a.old
  have b : T < left p x := by
    unfold left x
    rw [show -1-↑(-1-(u-H)).toNat = u-H by omega]
    exact a.fresh
  have f : T < right p (2*j+x+1) := by
    unfold right
    rw [show ((2*j+x+1:ℕ):ℤ) = u+H by unfold j x; omega]
    exact a.mirror
  refine ⟨m,b,f,m.trans_lt f,?_⟩
  change left p (2*x+j+1) < left p x
  unfold left
  rw [show -1-↑(2*x+j+1) = u-2*H by unfold x j; omega,
    show -1-↑x = u-H by unfold x; omega]
  exact a.earlier

theorem Beam.negative (a : Beam p T u H) (l : u < 0) (k : 0 ≤ u-H) :
    Through (left p) (right p) T (-1-u).toNat (u-H).toNat := by
  have b : Beam (RayMerge.reflect p) T (-1-u) (-H) := by
    constructor <;> unfold RayMerge.reflect
    · simpa using a.old
    · rw [show -1-(-1-u- -H) = u-H by omega]
      exact a.fresh
    · rw [show -1-(-1-u+ -H) = u+H by omega]
      exact a.mirror
    rw [show -1-(-1-u-2* -H) = u-2*H by omega,
      show -1-(-1-u- -H) = u-H by omega]
    exact a.earlier
  have v := b.positive (by omega) (by omega)
  rw [left_reflect,show -1-(-1-u- -H) = u-H by omega] at v
  exact v

theorem Beam.translate (a : Beam p T u H) (m : ℤ) :
    Beam (line p m 1) T (u-m) H := by
  constructor <;> unfold line <;> rw [one_mul]
  · simpa using a.old
  · rw [show u-m-H+m = u-H by omega]
    exact a.fresh
  · rw [show u-m+H+m = u+H by omega]
    exact a.mirror
  rw [one_mul,show u-m-2*H+m = u-2*H by omega,show u-m-H+m = u-H by omega]
  exact a.earlier

theorem Swing.lift (b : Peak (line p y d) T) (z : Swing (line p y d) T i h) :
    Beam p T (d*i+y) (d*h) := by
  refine ⟨b.old i z.inside,?_,?_,?_⟩
  · rw [show d*i+y-d*h = d*(i-h)+y by ring]
    exact z.target
  · rw [show d*i+y+d*h = d*(i+h)+y by ring]
    exact z.mirror
  rw [show d*i+y-2*(d*h) = d*(i-2*h)+y by ring, show d*i+y-d*h = d*(i-h)+y by ring]
  exact z.turn

end Erdos195.Torque
