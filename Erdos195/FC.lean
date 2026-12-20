/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The three predicate definitions are copied verbatim from
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` at
`63eb22e8159108937f58d1ddfef88ebba2342cbe`. The remaining proofs are local.
-/

variable {α : Type*} [AddCommMonoid α]

/--
A list version of `Set.IsAPOfLengthWith`. Useful when order preservation is required, for example
when considering images under arbitrary functions.
-/
def List.IsAPOfLengthWith (s : List α) (l : ℕ) (a d : α) : Prop :=
  s = (List.range l).map (fun n ↦ a + n • d) ∨ s = (List.range l).reverse.map (fun n ↦ a + n • d)

/--
A list version of `Set.IsAPOfLength`. Useful when order preservation is required, for example
when considering images under arbitrary functions.
-/
def List.IsAPOfLength (s : List α) (l : ℕ) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/--
A function `f : β → α` has a monotone `k`-term arithmetic progression if there exists a choice
of indices `b 1 < b 2 < ... < b k` such that the subsequence `f (b i)` forms an increasing or
decreasing arithmetic progression of length `k`.
-/
def HasMonotoneAP {β : Type*} [Preorder β] (f : β → α) (k : ℕ) : Prop :=
  ∃ l : List β, (l.map f).IsAPOfLength k ∧ l.Pairwise (· < ·)

namespace Erdos195

/-- An arithmetic progression written in order of occurrence, not necessarily
in order of value. Equations for a negative difference are identical. -/
def FourFree (p : ℤ → ℕ) : Prop :=
  ∀ a b, p a < p b → p b < p (2*b-a) → p (2*b-a) < p (3*b-2*a) → False

/-- Precise interface with the Formal Conjectures convention. -/
theorem fourFree_iff (f : ℕ ≃ ℤ) :
    FourFree f.symm ↔ ¬ HasMonotoneAP f 4 := by
  constructor
  · rintro h ⟨l, ⟨a, d, he⟩, ho⟩
    have hl : l.length = 4 := by
      rcases he with he | he <;> simpa using congrArg List.length he
    obtain ⟨i, j, k, m, rfl⟩ := List.length_eq_four.mp hl
    have hij := List.pairwise_iff_getElem.mp ho 0 1 (by simp) (by simp) (by decide)
    have hjk := List.pairwise_iff_getElem.mp ho 1 2 (by simp) (by simp) (by decide)
    have hkm := List.pairwise_iff_getElem.mp ho 2 3 (by simp) (by simp) (by decide)
    change i < j at hij
    change j < k at hjk
    change k < m at hkm
    have heq : 2 * f j - f i = f k ∧ 3 * f j - 2 * f i = f m := by
      rcases he with he | he <;> norm_num [List.range_succ] at he <;> omega
    apply h (f i) (f j)
    · simpa using hij
    · simpa [heq.1] using hjk
    · simpa [heq.1, heq.2] using hkm
  · intro hn a b hab hbc hcd
    apply hn
    refine ⟨[f.symm a, f.symm b, f.symm (2*b-a), f.symm (3*b-2*a)],
      ⟨a, b-a, Or.inl ?_⟩, ?_⟩
    · norm_num [List.range_succ]
      omega
    · simp [hab, hbc, hcd, hab.trans hbc, hbc.trans hcd, (hab.trans hbc).trans hcd]

/-- Both extensions of an ordered triple are constrained in an enumeration. -/
theorem two_sided {p : ℤ → ℕ} (hi : Function.Injective p) (h : FourFree p)
    {a b : ℤ} (hab : p a < p b) (hbc : p b < p (2*b-a)) :
    p a < p (2*a-b) ∧ p (3*b-2*a) < p (2*b-a) := by
  have hn : a ≠ b := fun he => (ne_of_lt hab) (congrArg p he)
  constructor
  · rcases lt_trichotomy (p a) (p (2*a-b)) with ht | ht | ht
    · exact ht
    · have := hi ht
      omega
    · exfalso
      have hh := h (2*a-b) a ht
      rw [show 2*a-(2*a-b) = b by omega, show 3*a-2*(2*a-b) = 2*b-a by omega] at hh
      exact hh hab hbc
  · exact lt_of_le_of_ne (le_of_not_gt (h a b hab hbc)) (fun he => hn (by
      have := hi he
      omega))

/-- The first strictly larger value gives a three-term progression. -/
theorem unavoidable_three (f : ℕ ≃ ℤ) : HasMonotoneAP f 3 := by
  classical
  have hex : ∃ n, f 0 < f n := ⟨f.symm (f 0 + 1), by simp⟩
  let n := Nat.find hex
  have hn : f 0 < f n := Nat.find_spec hex
  have h0 : 0 < n := Nat.pos_of_ne_zero (fun he => (ne_of_lt hn) (congrArg f he.symm))
  let m := f.symm (2*f n - f 0)
  have hm : f m = 2*f n - f 0 := f.apply_symm_apply _
  have hnm : n < m := lt_of_le_of_ne (Nat.find_min' hex (m := m) (by omega))
    (fun he => (show f n ≠ f m by omega) (congrArg f he))
  refine ⟨[0, n, m], ⟨f 0, f n - f 0, Or.inl ?_⟩, ?_⟩
  · norm_num [List.range_succ]
    omega
  · simp [h0, hnm, h0.trans hnm]

end Erdos195
