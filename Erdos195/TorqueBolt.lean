import Erdos195.TorqueBeam

/-!
# Exact common angular scale and residue for three switches

All three switches start on the very same old triple. Their lengths
lie between 2d and 26d, even when d is arbitrarily far beyond the
seed mesh. The two outer sites straddle both the center and the
original ray boundary.
-/

namespace Erdos195.Torque
open RayMerge Sprocket Winch Beacon

/-- Entries of a bolt are (signed source, signed step).
Its target is the source minus the signed step. -/
structure Bolt (p : Ranking) (T g r : ℕ) (y : ℤ) (d : ℕ) (e : Edge) : Prop where
  beam : Beam p T e.1 e.2
  start : ∃ i : ℤ, i.natAbs ≤ 1 ∧ e.1 = d*i+y
  mesh : d ∣ e.2.natAbs
  residue : (g : ℤ) ∣ e.1-(-1-r)
  route : Route g e.2.natAbs
  close : (e.1-y).natAbs ≤ d
  lower : (e.1-y).natAbs + 2*d ≤ e.2.natAbs
  upper : e.2.natAbs ≤ 26*d

def Facing (e : Edge) := 0 ≤ e.1 ↔ 0 < e.2

variable {p : Ranking} {T g r d m n : ℕ} {y i h z : ℤ} {e : Edge}

theorem Swing.bolt (a : Site (-1-r) g y d) (b : Peak (line p y d) T)
    (w : Swing (line p y d) T i h) : Bolt p T g r y d (d*i+y,d*h) := by
  refine ⟨w.lift b,⟨i,w.inside,rfl⟩,?_,a.translate i,?_,?_,?_,?_⟩ <;> dsimp only
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right _ _
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_comm]
    exact a.track.route.trans (Route.small d (by have := w.large; omega) w.small)
  · rw [add_sub_cancel_right,Int.natAbs_mul,Int.natAbs_natCast]
    simpa using Nat.mul_le_mul_left d w.inside
  · rw [add_sub_cancel_right,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,
      Int.natAbs_natCast,Nat.mul_comm 2,← Nat.mul_add]
    exact Nat.mul_le_mul_left d w.large
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_comm 26]
  exact Nat.mul_le_mul_left d w.small

theorem Bolt.unique (a : Bolt p T g r y d e) (b : Bolt p T m n z d' e)
    (i : g.Coprime (Nat.factorial 26)) (j : m.Coprime (Nat.factorial 26))
    (l : r < g) (f : n < m) : g = m ∧ r = n := by
  have t := a.route.unique b.route i j
  subst m
  exact ⟨rfl,residue_unique a.residue b.residue l f⟩

theorem Bolt.outside (a : Bolt p T g r y d e) (v : Site (-1-r) g y d) (k : r < g) :
    (0 < e.2 ∧ e.1-e.2 < 0 ∧ 0 ≤ e.1+e.2) ∨
    (e.2 < 0 ∧ 0 ≤ e.1-e.2 ∧ e.1+e.2 < 0) := by
  have := a.lower
  have := v.center
  have := v.pos
  omega

/-- A direct demand through the actual −1|0 split, not merely an
order comparison produced by an unspecified interleaving. -/
theorem Bolt.sends (a : Bolt p T g r y d e) (v : Site (-1-r) g y d)
    (k : r < g) (o : Facing e) :
    Through (right p) (left p) T e.1.toNat (-1-(e.1-e.2)).toNat ∨
    Through (left p) (right p) T (-1-e.1).toNat (e.1-e.2).toNat := by
  rcases a.outside v k with ⟨i,j,_⟩|⟨i,j,_⟩
  · exact .inl (a.beam.positive (o.mpr i) j)
  exact .inr (a.beam.negative (by unfold Facing at o; omega) j)

theorem aligned (a : Function.Injective p) (f : FourFree p) (v : Site (-1-r) g y d)
    (b : Peak (line p y d) T) :
    ∃ e, Bolt p T g r y d e ∧ Facing e := by
  have l : 0 < (d:ℤ) := by have := v.pos; omega
  obtain ⟨i,h,w,t⟩ := sides (line_inj a l.ne' y) (line_free f _ _) b (-(y/d))
  refine ⟨_,w.bolt v b,?_⟩
  have s : 0 ≤ (d:ℤ)*i+y ↔ -(y/d) ≤ i := by
    rw [show -(y/d) ≤ i ↔ -i ≤ y/d by omega,Int.le_ediv_iff_mul_le l,neg_mul,mul_comm i]
    omega
  exact s.trans (t.trans (mul_pos_iff_of_pos_left l).symm)

end Erdos195.Torque
