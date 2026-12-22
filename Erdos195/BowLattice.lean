import Erdos195.BowWord

/-! # A full anchored class across both halves of any oriented lattice -/

namespace Erdos195.Bow
open Erdos195.Cable Erdos195.RayMerge Finset

variable {p : Ranking} {k : ℕ} {d : ℤ}

theorem sites (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0)
    (u : 0 < k) (v : k ≤ 2) :
    Porous k (fun y : ℕ => Heavy (Word p (z-d*(y+1)) d k)) := by
  let q : Ranking := fun i => p (z+d*i)
  have f : Function.Injective q := affine_inj a z w
  have g : FourFree q := affine_fourFree h z d
  obtain ⟨_,_,e⟩ := (merge_iff (right_inj f) (left_inj f)).mp
    ⟨q,f,g,Same.refl _,Same.refl _⟩
  exact (porous (right_inj f) (left_inj f) e u v).mono fun _ j => translate a z w j

/-- One complete progression of physical anchors in both directions.
For k=1 it is a parity class; for k=2, a ternary class. -/
theorem lattice (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0)
    (u : 0 < k) (v : k ≤ 2) :
    ∃ r : Fin (k+1), ∀ b : ℤ,
      Heavy (Word p (z+d*((k+1:ℤ)*b-(r.val+1))) d k) := by
  by_contra! no
  choose b f using no
  let U := univ.sup (fun i => (b i).toNat)
  let Z := z+d*((k+1:ℤ)*U)
  obtain ⟨r,g⟩ := sites a h Z w u v 1 0 (by decide)
  have vb : (b r).toNat ≤ U := le_sup (f := fun i => (b i).toNat) (mem_univ r)
  let n := ((U:ℤ)-b r).toNat
  have eq : (n:ℤ) = U-b r := by unfold n;omega
  let y := (k+1)*n+r.val
  have rd : y%(k+1)=r.val := by
    unfold y
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt r.isLt]
  have j := g y rd
  rw [zero_add,one_mul] at j
  apply f r
  convert j using 3
  unfold Z y
  push_cast
  rw [eq]
  ring

theorem permutation (f : ℕ ≃ ℤ) : HasMonotoneAP f 4 ∨
    ∀ z d : ℤ, d ≠ 0 → ∀ k : ℕ, 0 < k → k ≤ 2 →
      ∃ r : Fin (k+1), ∀ b : ℤ,
        Heavy (Word f.symm (z+d*((k+1:ℤ)*b-(r.val+1))) d k) :=
  or_iff_not_imp_left.mpr fun h z _ w k =>
    lattice (k := k) f.symm.injective ((fourFree_iff f).mpr h) z w

end Erdos195.Bow
