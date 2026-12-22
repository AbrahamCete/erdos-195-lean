import Erdos195.CraneFleet
import Erdos195.StretchFree

/-! # The harmonic valley exceptions form a free front -/

namespace Erdos195.Crane
open Erdos195.Cable Finset

open Erdos195.RayMerge Erdos195.Bow

variable {p : Ranking} {d : ℤ}

open Erdos195.Stretch

def Exceptions (p : Ranking) (z d : ℤ) := {n : ℤ | ¬ Heavy (Word p (z+d*n) d 2)}

theorem capped (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0) :
    Tree.Capped (Exceptions p z d) := by
  intro k r
  let m := (3:ℕ)^k
  have mp : 0 < m := by unfold m;positivity
  obtain ⟨i,u⟩ := lattice a h (z+d*r) (show d*m ≠ 0 by simp [w,mp.ne'])
    (by decide : 0<2) le_rfl
  refine ⟨-(i.val+1:ℤ),fun x b e t => ?_⟩
  let q := x / 3^k
  have g : (3:ℤ)*((q+(i.val+1))/3)-(i.val+1)=q := by unfold q;omega
  have v := Bow.zoom (u ((q+(i.val+1))/3)) mp
  apply b
  convert v using 2
  rw [show (↑(2:ℕ)+1:ℤ)=3 by norm_num,g,
    show (m:ℤ)=3^k by unfold m;norm_cast,←e]
  have f : x%3^k+3^k*q=x := Int.emod_add_mul_ediv x _
  linear_combination -d*f

/-- This uses an auxiliary total order. No well-ordering of the
complement or prescribed tie-breaking by the original ranks is asserted. -/
theorem front (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0) :
    let X := Exceptions p z d
    ∃ S : RelationZ, ∀ R : RelationZ, Line R → ∃ U : RelationZ,
      Line U ∧ Stretch.Safe 0 U ∧
      (∀ x ∈ X, ∀ y ∈ X, U x y ↔ R x y) ∧
      (∀ x ∈ X, ∀ y ∉ X, U x y) ∧
      (∀ x ∉ X, ∀ y ∉ X, U x y ↔ S x y) :=
  Tree.free (capped a h z w)

end Erdos195.Crane
