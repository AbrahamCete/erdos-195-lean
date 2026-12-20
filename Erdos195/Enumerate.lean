import Erdos195.Prefix
import Mathlib.Order.OrderIsoNat

/-! # Extracting an enumeration from a proper key -/

namespace Erdos195

/-- Compress gaps in any injective natural ranking. -/
theorem enumerate_ranking (p : Ranking) (hi : Function.Injective p) :
    ∃ f : ℕ ≃ ℤ, ∀ {i j : ℕ}, i < j → p (f i) < p (f j) := by
  let : Infinite (Set.range p) := (Set.infinite_range_of_injective hi).to_subtype
  let g := Nat.Subtype.orderIsoOfNat (Set.range p)
  let e := Equiv.ofInjective p hi
  refine ⟨g.toEquiv.trans e.symm, ?_⟩
  intro i j hij
  have he (k : ℕ) : p (e.symm (g k)) = (g k).val :=
    congrArg Subtype.val (e.apply_symm_apply (g k))
  change p (e.symm (g i)) < p (e.symm (g j))
  rw [he, he]
  exact g.strictMono hij

/-- Enough for the order to have finite initial intervals; the codomain
need not be countable or well ordered. -/
theorem enumerate_key {α : Type*} [LinearOrder α] (K : ℤ → α)
    (hi : Function.Injective K) (hf : ∀ x, {y | K y < K x}.Finite) :
    ∃ f : ℕ ≃ ℤ, ∀ {i j : ℕ}, i < j → K (f i) < K (f j) := by
  let S (x : ℤ) := {y | K y < K x}
  let p (x : ℤ) := (S x).ncard
  have hs {x y : ℤ} (h : K x < K y) : p x < p y := by
    have hsub : S x ⊆ S y := fun _ hz => lt_trans hz h
    exact Set.ncard_lt_ncard
      ((Set.ssubset_iff_of_subset hsub).mpr ⟨x, h, lt_irrefl _⟩) (hf y)
  have hpi : Function.Injective p := by
    intro x y he
    rcases lt_trichotomy (K x) (K y) with h | h | h
    · exact False.elim (ne_of_lt (hs h) he)
    · exact hi h
    · exact False.elim (ne_of_lt (hs h) he.symm)
  obtain ⟨f, hf⟩ := enumerate_ranking p hpi
  refine ⟨f, fun {i j} hij => ?_⟩
  rcases lt_trichotomy (K (f i)) (K (f j)) with h | h | h
  · exact h
  · exact False.elim (ne_of_lt (hf hij) (congrArg p (hi h)))
  · exact False.elim (lt_asymm (hf hij) (hs h))

/-- A rank model without ordered fours produces a counterexample to the
universal length-four claim in exactly the list-based formulation. -/
theorem counterexample_of_rank {p : Ranking} (hi : Function.Injective p) (h : FourFree p) :
    ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 := by
  obtain ⟨f, hf⟩ := enumerate_ranking p hi
  refine ⟨f, (fourFree_iff f).mp ?_⟩
  intro a b hab hbc hcd
  apply h a b
  · simpa using hf hab
  · simpa using hf hbc
  · simpa using hf hcd

end Erdos195
