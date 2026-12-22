import Erdos195.TorqueMass
import Erdos195.TorqueSeal

/-!
# Eliminating the merged clock

The marked tests below are predicates of two rank prefixes and the
two internal orders alone. In particular, even the choices of the
three sites and the renewal mesh may be made before any interleaving.
-/

namespace Erdos195.Torque
open RayMerge Sprocket Winch Beacon

structure Ridge (A B : Ray) (U T : ℕ) (y : ℤ) (d : ℕ) : Prop where
  old : ∀ i : ℤ, i.natAbs ≤ 1 → Past A B U T (d*i+y)
  wide : ∀ t h, Width t h → Past A B U T (d*(t-h)+y) → Past A B U T (d*t+y) →
    Past A B U T (d*(t+h)+y) → False

/-- The Turn is genuinely internal. Only the comparison of the two
sites on the target arm is needed; no cross-clock value is compared. -/
structure Catch (A B : Ray) (U T g r : ℕ) (y : ℤ) (d : ℕ) (e : Edge) : Prop where
  start : ∃ i : ℤ, i.natAbs ≤ 1 ∧ e.1 = d*i+y
  old : Past A B U T e.1
  fresh : ¬ Past A B U T (e.1-e.2)
  mirror : ¬ Past A B U T (e.1+e.2)
  direction : (0 < e.2 ∧ e.1-e.2 < 0 ∧ 0 ≤ e.1+e.2) ∨
    (e.2 < 0 ∧ 0 ≤ e.1-e.2 ∧ e.1+e.2 < 0)
  earlier : RayMerge.sum A B (e.1-2*e.2) < RayMerge.sum A B (e.1-e.2)
  mesh : d ∣ e.2.natAbs
  residue : (g : ℤ) ∣ e.1-(-1-r)
  route : Route g e.2.natAbs
  low : 2*d ≤ e.2.natAbs
  high : e.2.natAbs ≤ 26*d

variable {A B : Ray} {U T S g r d : ℕ} {p : Ranking} {y : ℤ} {e : Edge}

theorem Ridge.lift (b : Ridge A B U T y d)
    (u : ∀ z, p z ≤ S ↔ Past A B U T z) : Peak (line p y d) S :=
  ⟨fun i x => (u _).mpr (b.old i x), fun t h v x w z =>
    b.wide t h v ((u _).mp x) ((u _).mp w) ((u _).mp z)⟩

private theorem internal (b : Tracks A B p) {x z : ℤ}
    (m : (x < 0 ∧ z < 0) ∨ (0 ≤ x ∧ 0 ≤ z)) (t : p x < p z) :
    RayMerge.sum A B x < RayMerge.sum A B z := by
  rcases m with ⟨l,r⟩|⟨l,r⟩
  · rw [show x = -1-↑(-1-x).toNat by omega,show z = -1-↑(-1-z).toNat by omega] at t ⊢
    change left (RayMerge.sum A B) _ < left (RayMerge.sum A B) _
    rw [sum_left]
    exact (b.2 _ _).mpr t
  rw [← Int.toNat_of_nonneg l,← Int.toNat_of_nonneg r] at t ⊢
  change right (RayMerge.sum A B) _ < right (RayMerge.sum A B) _
  rw [sum_right]
  exact (b.1 _ _).mpr t

theorem Bolt.transfer (k : Bolt p S g r y d e) (l : r < g) (v : Site (-1-r) g y d)
    (t : Tracks A B p) (u : ∀ z, p z ≤ S ↔ Past A B U T z) :
    Catch A B U T g r y d e := by
  have n := k.outside v l
  exact ⟨k.start,(u _).mp k.beam.old,mt (u _).mpr k.beam.fresh.not_ge,
    mt (u _).mpr k.beam.mirror.not_ge,n,internal t (by omega) k.beam.earlier,
    k.mesh,k.residue,k.route,(Nat.le_add_left _ _).trans k.lower,k.upper⟩

def Stitched (A B : Ray) (U T g r : ℕ) (y : ℤ) (d : ℕ) : Prop :=
  ∃ u v w, Catch A B U T g r y d u ∧ Catch A B U T g r y d v ∧ Linked d u v ∧
    Catch A B U T g r y d w ∧ Facing w

/-- The common power of two survives at independent cuts. The
hypotheses refer solely to the original input rays. -/
theorem stitch (a : Function.Injective A) (b : Function.Injective B) (c : Clean A) (f : Clean B)
    (s : Sealed A B U T) (t : Sealed B A T U) (n : NoCross A B)
    (l : r < g) (v : Site (-1-r) g y d) (m : Ridge A B U T y d) :
    Stitched A B U T g r y d := by
  obtain ⟨p,S,j,k,o,u,_⟩ := realize a b c f s t n (m.old 0 (by decide))
  obtain ⟨l₁,l₂,l₃,h⟩ := cluster_at j k v (m.lift u)
  exact ⟨l₁,l₂,l₃,h.pos.transfer l v o u,h.neg.transfer l v o u,h.link,
    h.seam.transfer l v o u,h.facing⟩

end Erdos195.Torque
