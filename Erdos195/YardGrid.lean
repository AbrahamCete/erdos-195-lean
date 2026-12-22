import Erdos195.YardRay

/-! # An upper-three angular law in every prescribed spatial direction -/

namespace Erdos195.Yard
open Erdos195.Helm Erdos195.Spar Erdos195.RayMerge

open Erdos195.Keel

/-- The spatial ray, temporal direction and an arbitrary lower bound on
the smaller coefficient can all be prescribed at once. -/
theorem grid {p : Ranking} (a : Function.Injective p) (h : FourFree p)
    (z d : ℤ) (e : d ≠ 0) (K T : ℕ) (s : Bool) :
    ∃ x y : ℕ, T ≤ x ∧ Wide K x y ∧
      Sign s (p (z+d*x)) (p (z+d*y)) := by
  let q : Ranking := fun i => p (z+d*i)
  have f : Function.Injective q := affine_inj a z e
  have g : FourFree q := affine_fourFree h z d
  obtain ⟨ca,_,w⟩ := (merge_iff (right_inj f) (left_inj f)).mp
    ⟨q,f,g,Same.refl _,Same.refl _⟩
  exact signs (right_inj f) (left_inj f) ca w K T s

theorem permutation (f : ℕ ≃ ℤ) : HasMonotoneAP f 4 ∨
    ∀ z d : ℤ, d ≠ 0 → ∀ (K T : ℕ) (s : Bool),
      ∃ x y : ℕ, T ≤ x ∧ Wide K x y ∧
        Sign s (f.symm (z+d*x)) (f.symm (z+d*y)) :=
  or_iff_not_imp_left.mpr fun h => grid f.symm.injective ((fourFree_iff f).mpr h)

/-- No condition z < d is necessary here. -/
def Every (A : Ray) :=
  ∀ z d : ℕ, 0 < d → ∀ (K T : ℕ) (s : Bool),
    ∃ x y : ℕ, T ≤ x ∧ Wide K x y ∧ Sign s (A (z+d*x)) (A (z+d*y))

theorem on_ray {A B : Ray} (a : Function.Injective A) (b : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (h : NoCross A B) : Every A := by
  obtain ⟨p,hi,cf,t⟩ := (merge_iff a b).mpr ⟨ca,cb,h⟩
  intro z d e K T s
  obtain ⟨x,y,u,w,v⟩ := grid hi cf z d (by omega) K T s
  have q : ∀ i : ℕ, p (↑z+↑d*↑i) = RayMerge.right p (z+d*i) := by
    intro i
    simp [RayMerge.right]
  rw [q,q] at v
  refine ⟨x,y,u,w,?_⟩
  cases s
  · exact (t.1 _ _).mpr v
  exact (t.1 _ _).mpr v

theorem pair {A B : Ray} (a : Function.Injective A) (b : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (h : NoCross A B) :
    Every A ∧ Every B :=
  ⟨on_ray a b ca cb h,on_ray b a cb ca h.flip⟩

end Erdos195.Yard
