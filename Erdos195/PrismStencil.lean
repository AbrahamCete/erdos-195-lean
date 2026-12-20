import Erdos195.PrismBoxes

/-!
# Exact-cut stencils

Even prescribing infinitely many cuts does not give a contradiction
on a sample that is locally cheap in the sense below. Costs count
only distinct folded residues, and only two consecutive shells at once.
-/

namespace Erdos195.Prism
open Mantissa

theorem reflect {U q : ℕ} (x : ℤ) (hp : Near (2*U) (angle q (mag x))) :
    Near (2*U) (angle q x) := by
  by_cases hx : x < 0
  · have he : (mag x : ℤ) = -1-x := by unfold mag; rw [ite_eq_left hx]; omega
    rw [show angle q x = -angle q (mag x) by unfold angle; rw [he]; ring]
    exact hp.neg
  have he : (mag x : ℤ) = x := by unfold mag; rw [ite_eq_right hx]; omega
  rwa [he] at hp

theorem residue {U q : ℕ} (x : ℤ)
    (h : Near (2*U) (angle q (mag x % (4*U)))) :
    Near (2*U) (angle q x) := by
  have hp : Near (2*U) (angle q (mag x)) := by
    refine h.shift (t := (q:ℤ) * (mag x / (4*U) : ℕ)) ?_
    have he := (congrArg (fun z : ℕ => angle q z) (Nat.mod_add_div (mag x) (4*U))).symm
    refine he.trans ?_
    unfold angle
    push_cast
    ring
  exact reflect x hp

/-- Sufficient local hypothesis for one coordinate. -/
theorem chart {S : Set ℤ} {R U V : ℕ} (hu : 0 < U) (E : Finset ℕ)
    (cost : 4 ^ E.card * R ≤ U)
    (cover : ∀ x ∈ S, R ≤ mag x → mag x < V → mag x % (4*U) ∈ E) :
    Nonempty (Chart (fun w => w.Marked S) R U V) := by
  obtain ⟨q,hq,hb,h⟩ := approximate E (show (0:ℤ) < 2*U by omega)
  apply chart_of_near hq ((Nat.mul_le_mul_right R hb).trans cost)
  exact fun x hx hl ht => residue x (h _ (cover x hx hl ht))

/-- The order on the whole of ℤ realizes the exact cuts. Only the
prohibition of ordered fours is restricted to the given sample. -/
theorem stencil (L : Ladder) (S : Set ℤ)
    (E : ℕ → Finset ℕ) (cost : ∀ i, 4 ^ (E i).card * L.R i ≤ L.R (i+1))
    (cover : ∀ i x, x ∈ S → L.R i ≤ mag x → mag x < L.R (i+2) →
      mag x % (4*L.R (i+1)) ∈ E i) :
    ∃ f : ℕ ≃ ℤ, Cuts L.R f ∧ Avoids S f.symm := by
  apply Ladder.model
  exact fun i => Classical.choice
    (chart (by have := L.big (i+1); omega) (E i) (cost i) (cover i))

/-- No bounded collection of extra signed radii can refute all
sufficiently separated exact interval cuts, even with full access to
the initial interval. -/
theorem finite_stencil (L : Ladder) (F : Finset ℕ)
    (cost : ∀ i, 4 ^ F.card * L.R i ≤ L.R (i+1)) :
    ∃ f : ℕ ≃ ℤ, Cuts L.R f ∧
      Avoids {x | mag x < L.R 0 ∨ mag x ∈ F} f.symm := by
  let E (i : ℕ) := F.image (fun m => m % (4*L.R (i+1)))
  have count (i : ℕ) : (E i).card ≤ F.card := Finset.card_image_le
  refine stencil L _ E (fun i => (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 4) (count i))).trans (cost i)) ?_
  intro i x hx hl _
  apply Finset.mem_image_of_mem
  exact (show mag x < L.R 0 ∨ mag x ∈ F from hx).resolve_left
    (not_lt.mpr ((L.mono (Nat.zero_le i)).trans hl))

end Erdos195.Prism
