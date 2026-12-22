import Erdos195.CapstanScale
import Erdos195.BeaconTriple

/-!
# Opposite tests at every mesh, with a single initial visit

Choose any earliest point for the origin. There are no other
activation or large-scale hypotheses on either sign.
-/

namespace Erdos195.Capstan
open Erdos195.RayMerge Erdos195.Beacon Finset

def down (p : Ranking) : Ray := fun u => p (- (u:ℤ))

variable {p : Ranking} {z d : ℤ} {K n : ℕ}

theorem wheel (a : Function.Injective p) (b : FourFree p)
    (e : ∀ i, p 0 ≤ p i) (n : ℕ) : Wheel (right p) (down p) n := by
  refine ⟨?_,?_,right_inj a,?_,?_⟩
  · intro s g _ _
    exact clean b _ _ _ _ (by omega) (by omega)
  · intro u _ _ h j
    have q : 0 < u := by
      by_contra! h'
      rw [show 2*u=u by omega] at h
      exact h.false
    have t := b 0 u (lt_of_le_of_ne (e _) (a.ne (by omega)))
    rw [show 2*(u:ℤ)-0 = ((2*u:ℕ):ℤ) by omega,
      show 3*(u:ℤ)-2*0 = ((3*u:ℕ):ℤ) by omega] at t
    exact t h j
  · intro u f l _
    exact a.ne (show (u:ℤ) ≠ -(f:ℤ) by omega)
  intro u f l m h j
  apply lt_of_le_of_ne (le_of_not_gt _) (a.ne (show -((u+2*f:ℕ):ℤ) ≠ -(f:ℤ) by omega))
  intro o
  have t := b ((2*u+f:ℕ):ℤ) u h
  rw [show 2*(u:ℤ)-((2*u+f:ℕ):ℤ) = -f by omega,
    show 3*(u:ℤ)-2*((2*u+f:ℕ):ℤ) = -((u+2*f:ℕ):ℤ) by omega] at t
  exact t j o

/-- The first site need only be earliest on the chosen lattice. -/
theorem at_mesh (a : Function.Injective p) (b : FourFree p) (t : d ≠ 0)
    (e : ∀ i : ℤ, p z ≤ p (d*i+z)) (n : ℕ) :
    Wheel (right (line p z d)) (down (line p z d)) n := by
  refine wheel (Beacon.line_inj a t z) (Beacon.line_free b z d) (fun i => ?_) n
  exact (show line p z d 0 = p z by simp [line]).le.trans (e i)

theorem signed (a : Function.Injective p) (b : FourFree p) (t : d ≠ 0)
    (e : ∀ i : ℤ, p z ≤ p (d*i+z)) (g : 108*K ≤ n) :
    let Q := right (line p z d)
    let R := down (line p z d)
    K ≤ 17*(paid Q R n K).card ∧ K ≤ 17*(paid R Q n K).card := by
  have l := at_mesh a b t e n
  have h := at_mesh (d := -d) (z := z) a b (neg_ne_zero.mpr t)
    (fun i => by rw [neg_mul, ← mul_neg]; exact e _) n
  have j : right (line p z (-d)) = down (line p z d) := by
    funext u; simp [right,down,line]
  have k : down (line p z (-d)) = right (line p z d) := by
    funext u; simp [right,down,line]
  rw [j,k] at h
  exact ⟨l.quota g,h.quota g⟩

end Erdos195.Capstan
