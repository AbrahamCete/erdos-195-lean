import Erdos195.RigidTail

/-! # Adjacent comparisons in signed binary orders -/

namespace Erdos195

def Neighbours (e : Preference) (x y : ℤ) : Prop :=
  code e x < code e y ∧ ∀ z, code e x < code e z → code e z < code e y → False

variable {e : Preference} {x y z : ℤ}

/-- There is no chain of three consecutive elements. The middle key can
be copied to any finite precision by translating by a large power of two. -/
theorem Neighbours.disjoint (h : Neighbours e x y) (h' : Neighbours e y z) : False := by
  obtain ⟨i,hi,hi'⟩ : ∃ i, (∀ j, j < i → key e x j = key e y j) ∧
      key e x i < key e y i := h.1
  obtain ⟨k,hk,hk'⟩ : ∃ k, (∀ j, j < k → key e y j = key e z j) ∧
      key e y k < key e z k := h'.1
  let u := (2:ℤ)^(i+k+1)*1+y
  have he (j : ℕ) (hj : j < i+k+1) : key e u j = key e y j :=
    key_below e hj y 1
  have h₁ : code e x < code e u :=
    ⟨i,fun j hj => (hi j hj).trans (he j (by omega)).symm,
      show key e x i < key e u i by rw [he i (by omega)]; exact hi'⟩
  have h₂ : code e u < code e z :=
    ⟨k,fun j hj => (he j (by omega)).trans (hk j hj),
      show key e u k < key e z k by rw [he k (by omega)]; exact hk'⟩
  have hu : u ≠ y := by
    unfold u
    have : 0 < (2:ℤ)^(i+k+1) := by positivity
    omega
  rcases lt_or_gt_of_ne ((code_injective e).ne hu) with hlt | hgt
  · exact h.2 u h₁ hlt
  · exact h'.2 u hgt h₂

/-- Swap an arbitrary set of adjacent pairs in a binary order. -/
def Reorder (e : Preference) (S : RelationZ) (x y : ℤ) : Prop :=
  (code e x < code e y ∧ ¬ S x y) ∨ S y x

theorem reorder_line {S : RelationZ} (hn : ∀ x y, S x y → Neighbours e x y) :
    Line (Reorder e S) := by
  constructor
  · rintro a b (⟨hab,h₁⟩ | hba) (⟨hba',h₂⟩ | hab')
    · exact lt_asymm hab hba'
    · exact h₁ hab'
    · exact h₂ hba
    · exact lt_asymm (hn _ _ hba).1 (hn _ _ hab').1
  · rintro a b c (⟨hab,h₁⟩ | hba) (⟨hbc,h₂⟩ | hcb)
    · exact Or.inl ⟨hab.trans hbc,fun hs => (hn _ _ hs).2 b hab hbc⟩
    · have hlt : code e a < code e c := by
        rcases lt_trichotomy (code e a) (code e c) with h | he | h
        · exact h
        · have := code_injective e he
          subst c
          exact (h₁ hcb).elim
        · exact ((hn _ _ hcb).2 a h hab).elim
      exact Or.inl ⟨hlt,fun hs => (hn _ _ hs).disjoint (hn _ _ hcb)⟩
    · have hlt : code e a < code e c := by
        rcases lt_trichotomy (code e a) (code e c) with h | he | h
        · exact h
        · have := code_injective e he
          subst c
          exact (h₂ hba).elim
        · exact ((hn _ _ hba).2 c hbc h).elim
      exact Or.inl ⟨hlt,fun hs => (hn _ _ hba).disjoint (hn _ _ hs)⟩
    · exact ((hn _ _ hcb).disjoint (hn _ _ hba)).elim
  · intro a b hab
    rcases lt_or_gt_of_ne ((code_injective e).ne hab) with h | h
    · by_cases hs : S a b
      · exact Or.inr (Or.inr hs)
      · exact Or.inl (Or.inl ⟨h,hs⟩)
    · by_cases hs : S b a
      · exact Or.inl (Or.inr hs)
      · exact Or.inr (Or.inl ⟨h,hs⟩)

end Erdos195
