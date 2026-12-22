import Erdos195.BillowFourth
import Erdos195.SurgeRay

/-!
# Quadratic outward recurrence on every individual ray

The original ray clock is used without changing its timestamps. In
particular, the two halves need not have an admissible interleaving.
-/

namespace Erdos195.Billow

open Finset Real

variable {w : ℕ → ℕ} {p : Ranking}

structure Law (w : ℕ → ℕ) : Prop where
  intrinsic : ¬ Summable (flux w)
  robust : ∀ E, ¬ Summable (toll w E)
  simultaneous : Billows w

theorem Law.fourth (h : Law w) :
    ¬ Summable (fun k : ℕ => √(√((triples w (2^k) ∅).card / ((2:ℝ)^k)^2))) := by
  intro hs
  apply h.robust (fun _ => ∅)
  change Summable (fun k => toll w (fun _ => ∅) k)
  simpa only [toll,card_empty,Nat.cast_zero,zero_div,sqrt_zero,zero_add] using hs

theorem law (hw : Function.Injective w) (h : AgainstRay w) : Law w :=
  ⟨divergent hw h,fourth_root hw h,billow hw h⟩

theorem progression (hw : Function.Injective w) (h : AgainstRay w)
    (r : ℕ) {d : ℕ} (hd : 0 < d) : Law (fun i => w (r+d*i)) := by
  apply law
  · intro i j e
    exact Nat.mul_left_cancel hd (Nat.add_left_cancel (hw e))
  intro a t ht l m u
  apply h (r+d*a) (d*t) (Nat.mul_pos hd ht)
  · convert l using 2 <;> ring
  · convert m using 2 <;> ring
  · convert u using 2; ring

theorem ray {A : RayMerge.Ray} (ha : Function.Injective A) (ca : RayMerge.Clean A) :
    Law A := by
  apply law ha
  intro a t _ x y z
  exact ca _ _ _ _ (by omega) (by omega) x y z

theorem lattice (hp : Function.Injective p) (h : FourFree p) (r : ℤ)
    {d : ℤ} (hd : d ≠ 0) : Law (fun i : ℕ => p (r+d*i)) := by
  have a := Outward.against (affine_fourFree h r d)
  apply law
  · intro i j e
    exact Nat.cast_injective (R := ℤ) (affine_inj hp r hd e)
  intro x t ht u v y
  apply a x t (by omega) (by omega)
  · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using u
  · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using v
  · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using y

/-- All oriented arithmetic rays in any candidate permutation. -/
theorem permutation (f : ℕ ≃ ℤ) :
    HasMonotoneAP f 4 ∨ ∀ r d : ℤ, d ≠ 0 → Law (fun i : ℕ => f.symm (r+d*i)) :=
  or_iff_not_imp_left.mpr fun h4 r _ => lattice f.symm.injective ((fourFree_iff f).mpr h4) r

end Erdos195.Billow
