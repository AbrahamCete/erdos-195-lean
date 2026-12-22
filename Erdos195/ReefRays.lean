import Erdos195.ReefTimes

/-! # The guided recurrence test for arbitrary permutations and arbitrary clean pairs -/

namespace Erdos195.Reef
open RayMerge Filter

def Law (p : Ranking) (r d : ℤ) := ∀ {N : ℕ} (a : Rule N),
  (∃ z, |z| ≤ alphabet N ∧ z%2=1 ∧ Frequent p a.guide r d z) ∧
  ∀ ρ : ℕ → ℕ, Monotone ρ → Tendsto ρ atTop atTop →
    ∃ (Y : ℕ → ℤ) (z : ℤ), Follows a ρ Y ∧ |z| ≤ alphabet N ∧ z%2=1 ∧ Recurs p N r d z Y

variable {p : Ranking} {r d : ℤ} {A B : Ray}

theorem lattice (hp : Function.Injective p) (h4 : FourFree p) (r d : ℤ) (hd : 0 < d) :
    Law p r d :=
  fun a => ⟨fixed a.guide hp h4 r d hd,fun _ hm hu => path a hm hu hp h4 r d hd⟩

theorem permutation (f : ℕ ≃ ℤ) :
    HasMonotoneAP f 4 ∨ ∀ r d : ℤ, 0 < d → Law f.symm r d :=
  or_iff_not_imp_left.mpr fun h4 => lattice f.symm.injective ((fourFree_iff f).mpr h4)

theorem pair (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : Clean A) (cb : Clean B) (nc : NoCross A B) (r d : ℤ) (hd : 0 < d) :
    Law (both A B) r d := by
  obtain ⟨p,hp,h4,ht⟩ := (merge_iff ha hb).mpr ⟨ca,cb,nc⟩
  intro N a
  obtain ⟨⟨z,hz,ho,hw⟩,hf⟩ := lattice hp h4 r d hd a
  refine ⟨⟨z,hz,ho,fun J T => ?_⟩,?_⟩
  · obtain ⟨S,hs⟩ := later ha hb ht T
    obtain ⟨j,y,hj,hc,h⟩ := hw J S
    exact ⟨j,y,hj,hc,h.pull hd ht hs⟩
  intro ρ hm hu
  obtain ⟨Y,u,hy,hu',ho',he⟩ := hf ρ hm hu
  refine ⟨Y,u,hy,hu',ho',fun J T => ?_⟩
  obtain ⟨S,hs⟩ := later ha hb ht T
  obtain ⟨j,y,hj,hc,h⟩ := he J S
  exact ⟨j,y,hj,hc,h.pull hd ht hs⟩

theorem rectangle (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : Clean A) (cb : Clean B) (hd : 0 < d) (h : ¬ Law (both A B) r d) :
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x := by
  by_contra! hh
  exact h (pair ha hb ca cb hh r d hd)

end Erdos195.Reef
