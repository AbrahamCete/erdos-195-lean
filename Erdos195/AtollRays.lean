import Erdos195.AtollLattices

/-! # The common thin path in the two original clocks -/

namespace Erdos195.Atoll
open Reef Filter RayMerge

/-- A necessary condition on one ranking. In the two-ray instance
only same-side triples occur: the two clocks are never compared. -/
def Law (p : Ranking) := ∀ (s : Script) (ρ : ℕ → ℕ), Tendsto ρ atTop atTop →
  ∃ Y, Shadows s ρ Y ∧ Tracks p Y

variable {p : Ranking} {A B : Ray}

theorem law (hp : Function.Injective p) (h4 : FourFree p) : Law p :=
  fun s _ hρ => atoll s hρ hp h4

theorem permutation (f : ℕ ≃ ℤ) :
    HasMonotoneAP f 4 ∨ Law f.symm :=
  or_iff_not_imp_left.mpr fun h4 => law f.symm.injective ((fourFree_iff f).mpr h4)

theorem Tracks.pull {Y : ℕ → ℤ} (h : Tracks p Y)
    (ha : Function.Injective A) (hb : Function.Injective B)
    (ht : Same A (right p) ∧ Same B (left p)) : Tracks (both A B) Y := by
  intro r d hd ho
  obtain ⟨z,hz,hz',hw⟩ := h r d hd ho
  refine ⟨z,hz,hz',fun J T L => ?_⟩
  obtain ⟨S,hs⟩ := later ha hb ht T
  obtain ⟨j,y,hj,hc,hh⟩ := hw J S L
  exact ⟨j,y,hj,hc,hh.pull hd ht hs⟩

theorem pair (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : Clean A) (cb : Clean B) (nc : NoCross A B) : Law (both A B) := by
  obtain ⟨p,hp,h4,ht⟩ := (merge_iff ha hb).mpr ⟨ca,cb,nc⟩
  intro s ρ hρ
  obtain ⟨Y,hs,h⟩ := atoll s hρ hp h4
  exact ⟨Y,hs,h.pull ha hb ht⟩

/-- Failure to shadow even one online prescription forces a literal
rectangle, without choosing an interleaving or either orientation. -/
theorem rectangle (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : Clean A) (cb : Clean B) (h : ¬ Law (both A B)) :
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x := by
  by_contra! hh
  exact h (pair ha hb ca cb hh)

end Erdos195.Atoll
