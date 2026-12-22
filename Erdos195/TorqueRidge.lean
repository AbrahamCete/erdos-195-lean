import Erdos195.TorqueRectangle

/-!
# Locating the peak from the two input prefixes only

No compatibility or four-avoidance hypothesis enters this choice.
The auxiliary coding is used solely to maximize the mesh. It does
not supply a common admissible order.
-/

namespace Erdos195.Torque
open RayMerge Sprocket Beacon

variable {A B : Ray} {U T g r : ℕ}

theorem ridge (a : Function.Injective A) (b : Function.Injective B) (h : r < g)
    (v : ∀ i : ℤ, i.natAbs ≤ 1 → Past A B U T (g*i+(-1-r))) :
    ∃ y d, Site (-1-r) g y d ∧ Ridge A B U T y d := by
  classical
  let p := RayMerge.sum (fun i => 2*A i) (fun i => 2*B i+1)
  have pi : Function.Injective p := by
    refine sum_inj ?_ ?_ ?_
    · intro i j e
      exact a (by dsimp only at e; omega)
    · intro i j e
      exact b (by dsimp only at e; omega)
    intro i j
    omega
  let S := 2*(U+T)+1
  have bounded (z : ℤ) (m : Past A B U T z) : p z ≤ S := by
    unfold p RayMerge.sum S
    unfold Past at m
    dsimp only
    split <;> split at m <;> omega
  let q := fun z => if Past A B U T z then p z else p z+S+1
  have eq (z : ℤ) : q z ≤ S ↔ Past A B U T z := by
    unfold q
    split
    · exact iff_of_true (bounded _ ‹_›) ‹_›
    exact iff_of_false (by omega) ‹_›
  have qi : Function.Injective q := by
    intro x y e
    have m := eq x
    rw [e,eq] at m
    unfold q at e
    rw [m] at e
    split at e <;> exact pi (by omega)
  obtain ⟨y,d,s,l⟩ := mesh (T := S) (r := -1-r) (g := g) qi (by omega)
    (fun i u => (eq _).mpr (v i u))
  refine ⟨y,d,s,fun i u => (eq _).mp (l.old i u),?_⟩
  exact fun t k m x j z => l.wide t k m ((eq _).mpr x) ((eq _).mpr j) ((eq _).mpr z)

end Erdos195.Torque
