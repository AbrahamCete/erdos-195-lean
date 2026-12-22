import Erdos195.CrestFlush

/-! # Price-sensitive popular rainbow matchings at every late cut -/

namespace Erdos195.Crest
open Erdos195.Gale Erdos195.Squall Finset

open Filter

/-- All conclusions at the same corrected last passage as Gale. -/
def Law (p : Ranking) :=
  ∀ {F}, Price F → ∀ {ε}, 0 < ε → ∀ J N C r,
    ∀ᶠ T : ℕ in atTop, ∀ α : ℝ, 0 ≤ α → α+ε ≤ 1 → ∃ k b,
      Scene p F T α ε J N C r k b ∧ Ready k b ∧
        Flush p (2^k) T (mesh k b) (2^scale b) (width k b)

variable {p : Ranking} {d : ℤ}

theorem reinforce (hp : Function.Injective p) (law : Gale.Law p) : Law p := by
  intro F hf ε he J N C r
  obtain ⟨K,hK⟩ := eventually_atTop.mp enough
  filter_upwards [law hf he (J+K) N C r] with T ht
  intro α ha hv
  obtain ⟨k,b,q⟩ := ht α ha hv
  have hh := q.height
  have h := hK k (by omega) b q.small
  exact ⟨k,b,{q with height := by omega},h,h.flush q.dip hp q.safe⟩

theorem crest (hp : Function.Injective p) (h4 : Surge.TailFree p) : Law p :=
  reinforce hp (gale hp h4)

theorem lattice (hp : Function.Injective p) (h4 : FourFree p) (r : ℤ) (hd : d ≠ 0) :
    Law (fun x => p (r+d*x)) :=
  reinforce (affine_inj hp r hd) (Gale.lattice hp h4 r hd)

theorem permutation (f : ℕ ≃ ℤ) :
    HasMonotoneAP f 4 ∨ ∀ r d : ℤ, d ≠ 0 → Law (fun x => f.symm (r+d*x)) :=
  or_iff_not_imp_left.mpr fun h4 r _ => lattice f.symm.injective ((fourFree_iff f).mpr h4) r

theorem progression {A : RayMerge.Ray} (ha : Function.Injective A) (ca : RayMerge.Clean A)
    (u : ℕ) {D : ℕ} (hd : 0 < D) : Law (Surge.clock fun i => A (u+D*i)) := by
  refine reinforce (Surge.clock_inj ?_) (Gale.progression ha ca u hd)
  intro x y he
  exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel (ha he))

theorem ray {A : RayMerge.Ray} (ha : Function.Injective A) (ca : RayMerge.Clean A) :
    Law (Surge.clock A) := reinforce (Surge.clock_inj ha) (Gale.ray ha ca)

end Erdos195.Crest
