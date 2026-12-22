import Erdos195.CraneMesh

/-! # All four harmonic words outside a logarithmic ternary mask -/

namespace Erdos195.Crane
open Erdos195.Cable Finset

open Erdos195.RayMerge Erdos195.Bow

variable {p : Ranking} {d : ℤ}

theorem sites (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0) :
    Comb (fun y : ℕ => Heavy (Word p (z-d*(y+1)) d 2)) := by
  let q : Ranking := fun i => p (z+d*i)
  have f : Function.Injective q := affine_inj a z w
  have g : FourFree q := affine_fourFree h z d
  obtain ⟨_,_,e⟩ := (merge_iff (right_inj f) (left_inj f)).mp
    ⟨q,f,g,Same.refl _,Same.refl _⟩
  exact (comb (right_inj f) (left_inj f) e).mono fun _ j => translate a z w j

theorem mask (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0)
    (j : ℕ) : Frugal (3^j) (j+1) (fun n => Heavy (Word p (z+d*n) d 2)) := by
  apply Frugal.global (by positivity)
  intro x
  obtain ⟨s,b,g⟩ := (sites a h (z+d*(x+1)) w).cover j
  refine ⟨s,b,fun n r => g n ?_⟩
  rwa [show z+d*(x+1)-d*(↑n+1)=z+d*(x-↑n) by ring]

theorem full (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0)
    (j : ℕ) : Frugal (3^j) (2*(j+2)) (fun n => Full p (z+d*n) d) := by
  have f (e : ℤ) (v : e ≠ 0) : Frugal (3^j) (j+2) (fun n => Twice p (z+e*n) e) := by
    rw [show j+2=1+(j+1) by omega]
    exact (once a h z v _).both (mask a h z v j)
  rw [two_mul]
  have g := (f d w).both (f _ (neg_ne_zero.mpr w)).mirror
  simpa only [neg_mul_neg,Full] using g

theorem permutation (f : ℕ ≃ ℤ) : HasMonotoneAP f 4 ∨ ∀ (z d : ℤ), d ≠ 0 →
    ∀ j : ℕ, Frugal (3^j) (2*(j+2)) (fun n => Full f.symm (z+d*n) d) :=
  or_iff_not_imp_left.mpr fun h z _ w =>
    full f.symm.injective ((fourFree_iff f).mpr h) z w

end Erdos195.Crane
