import Erdos195.BeaconMixed
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Dense columns from the absence of a complete rectangle

The relation is an obstruction, so the desired columns have few incident
edges. All arguments here are finite; no asymptotic graph theorem is used.
-/

namespace Erdos195.Stack

open Finset

def Grid (K : ℕ) (F : ℤ → ℤ → Prop) :=
  ∃ A B : Finset ℤ, K ≤ A.card ∧ K ≤ B.card ∧ ∀ a ∈ A, ∀ b ∈ B, F a b

abbrev Thin (K : ℕ) (F : ℤ → ℤ → Prop) := ¬ Grid K F

variable {K s m : ℕ} {F G : ℤ → ℤ → Prop} {A B : Finset ℤ}

theorem Grid.mono (h : Grid K F) (e : ∀ a b, F a b → G a b) : Grid K G := by
  obtain ⟨A,B,hA,hB,f⟩ := h
  exact ⟨A,B,hA,hB,fun a ha b hb => e a b (f a ha b hb)⟩

theorem transpose (h : Thin K F) : Thin K (fun a b => F b a) := by
  rintro ⟨A,B,hA,hB,f⟩
  exact h ⟨B,A,hB,hA,fun a ha b hb => f _ hb _ ha⟩

open scoped Classical

/-- How many rows in `A` are blocked at this column? -/
noncomputable def loss (F : ℤ → ℤ → Prop) (A : Finset ℤ) (b : ℤ) : ℕ :=
  (A.filter (fun a => F a b)).card

theorem union_bound {α : Type} (S : Finset α) (t : α → Finset ℤ) {k : ℕ}
    (h : ∀ a ∈ S, (t a).card ≤ k) : (S.biUnion t).card ≤ S.card*k := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum h

private theorem costly (h : Thin K F) (A B : Finset ℤ) :
    ∃ E : Finset ℤ, E.card ≤ 2^B.card*K ∧
      ∀ a ∈ A, K ≤ (B.filter (F a)).card → a ∈ E := by
  let t (I : Finset ℤ) := A.filter (fun a => K ≤ I.card ∧ ∀ i ∈ I, F a i)
  have cost (I : Finset ℤ) (_ : I ∈ B.powerset) : (t I).card ≤ K := by
    by_contra ht
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < (t I).card)
    exact h ⟨t I,I,by omega, (mem_filter.mp ha).2.1,
      fun x hx => (mem_filter.mp hx).2.2⟩
  refine ⟨_,(union_bound _ _ cost).trans (by rw [card_powerset]),?_⟩
  intro a ha he
  exact mem_biUnion.mpr ⟨B.filter (F a),mem_powerset.mpr (filter_subset _ _),
    mem_filter.mpr ⟨ha,he,fun i hi => (mem_filter.mp hi).2⟩⟩

private theorem count_cost (h : Thin K F) (A B : Finset ℤ) :
    ∑ b ∈ B, loss F A b ≤ A.card*K + (2^B.card*K)*B.card := by
  obtain ⟨E,he,hf⟩ := costly h A B
  have run (a : ℤ) (ha : a ∈ A) :
      (B.filter (F a)).card ≤ K + (if a ∈ E then B.card else 0) := by
    by_cases hm : a ∈ E
    · simp [hm,le_trans (card_filter_le _ _) (Nat.le_add_left _ K)]
    · have h₀ := mt (hf a ha) hm
      simp [hm]; omega
  have hc := sum_le_sum run
  rw [sum_add_distrib,← sum_filter] at hc
  have hsub : (A.filter (· ∈ E)).card ≤ 2^B.card*K :=
    (card_le_card (show A.filter (· ∈ E) ⊆ E from fun _ hx => (mem_filter.mp hx).2)).trans he
  simp only [sum_const,smul_eq_mul] at hc
  have heq : ∑ b ∈ B, loss F A b = ∑ a ∈ A, (B.filter (F a)).card := by
    simp only [loss,card_filter]
    exact sum_comm
  rw [heq]
  exact hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsub) _)

structure Size (K s m : ℕ) : Prop where
  pos : 1 ≤ m
  rows : 64*(K+1) ≤ s
  room : s ≤ m
  cost : 2*(2^s*K) ≤ m

theorem scarce (h : Thin K F) (c : Size K s m) (ha : A.card ≤ 16*m)
    (B : Finset ℤ) (hb : ∀ b ∈ B, m < loss F A b) : B.card < s := by
  by_contra! hbad
  obtain ⟨C,hc,he⟩ := exists_subset_card_eq hbad
  have l : ∑ _ ∈ C, m ≤ ∑ b ∈ C, loss F A b :=
    sum_le_sum (fun b h₀ => (hb b (hc h₀)).le)
  have hh := l.trans (count_cost h A C)
  simp only [sum_const,smul_eq_mul,he] at hh
  have e := Nat.mul_le_mul_right K ha
  have r := Nat.mul_le_mul_right s c.cost
  have t := Nat.mul_le_mul_right m c.rows
  nlinarith [c.pos]

/-- A uniformly bounded exceptional set, independent of the ambient columns. -/
theorem few (h : Thin K F) (c : Size K s m) (ha : A.card ≤ 16*m) :
    ∃ E : Finset ℤ, E.card ≤ s ∧ ∀ b, b ∉ E → loss F A b ≤ m := by
  let S : Set ℤ := { b | m < loss F A b }
  have hf : S.Finite := by
    by_contra hi
    obtain ⟨B,hb,he⟩ := Set.Infinite.exists_subset_card_eq hi s
    exact (scarce h c ha B (fun _ hx => hb hx)).ne he
  obtain ⟨E,he⟩ := hf.exists_finset_coe
  have mem (b : ℤ) : b ∈ E ↔ m < loss F A b := by
    change b ∈ (E : Set ℤ) ↔ _
    rw [he]; rfl
  exact ⟨E,(scarce h c ha _ (fun b => (mem b).mp)).le,
    fun b hb => le_of_not_gt (mt (mem b).mpr hb)⟩

end Erdos195.Stack
