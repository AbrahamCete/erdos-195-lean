import Erdos195.PrismModel
import Mathlib.Combinatorics.Compactness
import Erdos195.Bounds

/-!
# Finite deadlines and the exact missing compactness condition

A separate time bound is needed for each point, **fixed before**
looking at the finite sample. No order type is extracted from unbounded
finite permutations.
-/

namespace Erdos195.Prism

def Feasible (B : ℤ → ℕ) (W : Finset ℤ) : Prop :=
  ∃ p : Ranking, Set.InjOn p (↑W : Set ℤ) ∧
    (∀ x ∈ W, p x < B x) ∧ Avoids W p

theorem avoids_all (p : Ranking) : Avoids Set.univ p ↔ FourFree p := by
  constructor
  · intro h a b hab hbc hcd
    have he : a ≠ b := fun he => (lt_irrefl _ (he ▸ hab))
    exact h ⟨a,b,2*b-a,3*b-2*a,he,rfl,rfl⟩ ⟨trivial,trivial,trivial,trivial⟩
      ⟨hab,hbc,hcd⟩
  intro h w _ hw
  unfold Frame.Posted at hw
  rw [w.third,w.fourth] at hw
  exact h _ _ hw.1 hw.2.1 hw.2.2

theorem compact (B : ℤ → ℕ) :
    (∀ W : Finset ℤ, Feasible B W) ↔
      ∃ p : Ranking, Function.Injective p ∧ (∀ x, p x < B x) ∧ FourFree p := by
  classical
  constructor
  · intro h
    choose p hi hb hf using h
    let g (s : Finset ℤ) (x : s) : Fin (B x) := ⟨p s x, hb s x x.property⟩
    obtain ⟨χ,hχ⟩ := Finset.rado_selection_subtype (β := fun x => Fin (B x)) g
    let r (x : ℤ) : ℕ := (χ x).val
    have agree (s : Finset ℤ) :
        ∃ t : Finset ℤ, s ⊆ t ∧ ∀ x ∈ s, r x = p t x := by
      obtain ⟨t,ht,he⟩ := hχ s
      exact ⟨t, ht, fun x hx => congrArg Fin.val (he ⟨x,hx⟩)⟩
    refine ⟨r,?_,fun x => (χ x).isLt,(avoids_all r).mp ?_⟩
    · intro a b he
      obtain ⟨t,ht,hu⟩ := agree {a,b}
      rw [hu a (by simp),hu b (by simp)] at he
      exact hi t (ht (by simp : a ∈ ({a,b} : Finset ℤ)))
        (ht (by simp : b ∈ ({a,b} : Finset ℤ))) he
    intro w _ hw
    obtain ⟨t,ht,hu⟩ := agree {w.a,w.b,w.c,w.d}
    have hs : w.Marked t :=
      ⟨ht (by simp),ht (by simp),ht (by simp),ht (by simp)⟩
    unfold Frame.Posted at hw
    rw [hu w.a (by simp),hu w.b (by simp),hu w.c (by simp),hu w.d (by simp)] at hw
    exact hf t w hs hw
  rintro ⟨p,hi,hb,hf⟩ W
  exact ⟨p,hi.injOn,fun x _ => hb x,fun w _ =>
    (avoids_all p).mpr hf w ⟨trivial,trivial,trivial,trivial⟩⟩

end Erdos195.Prism
