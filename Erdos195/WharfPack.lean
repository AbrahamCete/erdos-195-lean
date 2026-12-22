import Erdos195.WharfMargin

/-! # Families of completely private exterior arms -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {I : ℕ → Finset ℕ} {J : Finset ℕ} {f : ℕ → ℕ} {j q r y : ℕ}

def used (I : ℕ → Finset ℕ) (r : ℕ) (J : Finset ℕ) (f : ℕ → ℕ) (b : Bool) :=
  J.biUnion (fun j => (slots (I j) r).image (fun z => track b z (f j)))

def Private (I : ℕ → Finset ℕ) (r : ℕ) (J : Finset ℕ) (f : ℕ → ℕ) :=
  ∀ (b : Bool), ∀ j ∈ J, ∀ z ∈ slots (I j) r, ∀ j' ∈ J, ∀ z' ∈ slots (I j') r,
    track b z (f j) = track b z' (f j') → j = j' ∧ z = z'

theorem slots_card (X : Finset ℕ) (r : ℕ) : #(slots X r) = #X*(r+1) := by
  simp [slots]

theorem used_card (u : ∀ i ∈ J, #(I i) ≤ q) (r : ℕ) (f : ℕ → ℕ) (b : Bool) :
    #(used I r J f b) ≤ #J*(q*(r+1)) := by
  apply card_biUnion_le_card_mul
  intro i h
  exact card_image_le.trans (by rw [slots_card];exact Nat.mul_le_mul_right _ (u i h))

theorem in_used (b : Bool) (a : j ∈ J) {z : Slot} (h : z ∈ slots (I j) r) :
    track b z (f j) ∈ used I r J f b :=
  mem_biUnion.mpr ⟨j,a,mem_image.mpr ⟨z,h,rfl⟩⟩

def Vacancy (I : ℕ → Finset ℕ) (r : ℕ) (J : Finset ℕ) (f : ℕ → ℕ) (j y : ℕ) :=
  y ∉ J.image f ∧ ∀ b : Bool,
    Set.InjOn (fun z => track b z y) (slots (I j) r : Set Slot) ∧
    ∀ z ∈ slots (I j) r, track b z y ∉ used I r J f b

def next (f : ℕ → ℕ) (j y i : ℕ) := if i = j then y else f i

theorem Vacancy.build (d : j ∉ J) (v : Vacancy I r J f j y)
    (s : Set.InjOn f (J : Set ℕ)) (p : Private I r J f) :
    Set.InjOn (next f j y) (insert j J : Finset ℕ) ∧ Private I r (insert j J) (next f j y) := by
  have g : ∀ i ∈ J, next f j y i = f i := fun i h => by
    have e : i ≠ j := by rintro rfl; contradiction
    simp [next,e]
  have t : next f j y j = y := by simp [next]
  constructor
  · intro i h i' h' e
    rcases mem_insert.mp h with rfl|a <;> rcases mem_insert.mp h' with rfl|a'
    · rfl
    · rw [t,g _ a'] at e
      exact (v.1 (mem_image.mpr ⟨_,a',e.symm⟩)).elim
    · rw [t,g _ a] at e
      exact (v.1 (mem_image.mpr ⟨_,a,e⟩)).elim
    · rw [g _ a,g _ a'] at e
      exact s a a' e
  intro b i h z u i' h' z' u' e
  rcases mem_insert.mp h with rfl|a <;> rcases mem_insert.mp h' with rfl|a'
  · rw [t] at e
    exact ⟨rfl,(v.2 b).1 u u' e⟩
  · rw [t,g _ a'] at e
    exact ((v.2 b).2 z u (e.symm ▸ in_used b a' u')).elim
  · rw [t,g _ a] at e
    exact ((v.2 b).2 z' u' (e ▸ in_used b a u)).elim
  rw [g _ a,g _ a'] at e
  exact p b i a z u i' a' z' u' e

end Erdos195.Wharf
