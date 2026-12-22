import Erdos195.SailFocus
import Erdos195.SurgeRay

/-! # The law separately on every ray, in its own clock -/

namespace Erdos195.Sail
open Tide Surf Filter

structure Law (p : Ranking) : Prop where
  full : ∀ t J, (trace (union p t) J).size = 1
  fixed : ∃ s, Uniform p s

variable {p : Ranking} {r d : ℤ}

theorem law (hp : Function.Injective p) (h4 : Surge.TailFree p) : Law p :=
  ⟨sail hp h4,uniform hp h4⟩

theorem Law.window (w : Law p) (t : Test) (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ n ≥ J, ∀ i ≥ n, (1-ε)*2^i < ((met (union p t) J i).card:ℝ) := by
  have ht := (trace (union p t) J).tend
  rw [w.full t J] at ht
  obtain ⟨n,hn⟩ := eventually_atTop.1
    (ht.eventually (lt_mem_nhds (sub_lt_self 1 he)))
  refine ⟨max J n,le_max_left _ _,fun i hi => (lt_div_iff₀ (by positivity)).mp ?_⟩
  rw [←area]
  exact hn i ((le_max_right _ _).trans hi)

/-- Arbitrary nonzero mesh, with either orientation. -/
theorem lattice (hp : Function.Injective p) (h4 : FourFree p) (r : ℤ) (hd : d ≠ 0) :
    Law (fun x => p (r+d*x)) :=
  law (affine_inj hp r hd) (Surge.global_tail (affine_fourFree h4 r d))

theorem permutation (f : ℕ ≃ ℤ) :
    HasMonotoneAP f 4 ∨ ∀ r d : ℤ, d ≠ 0 → Law (fun x => f.symm (r+d*x)) :=
  or_iff_not_imp_left.mpr fun h4 r _ => lattice f.symm.injective ((fourFree_iff f).mpr h4) r

/-- Even compatibility with another ray is not needed. At nonnegative
indices this clock is simply twice the input timestamp. -/
theorem ray {A : RayMerge.Ray} (ha : Function.Injective A) (ca : RayMerge.Clean A) :
    Law (Surge.clock A) := law (Surge.clock_inj ha) (Surge.clock_free ca)

theorem progression {A : RayMerge.Ray} (ha : Function.Injective A) (ca : RayMerge.Clean A)
    (u : ℕ) {D : ℕ} (hd : 0 < D) : Law (Surge.clock fun i => A (u+D*i)) := by
  apply ray
  · intro x y he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel (ha he))
  intro a b c e ha₀ ha₁
  apply ca
  · linarith [congrArg (D*·) ha₀]
  · linarith [congrArg (D*·) ha₁]

end Erdos195.Sail
