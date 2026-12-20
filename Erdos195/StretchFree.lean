import Erdos195.StretchTree

/-!
# Free ternary fronts need not be finite

A set can be put first in any order whatsoever, with a single common
tail, if at each ternary node it omits at least one child. No closedness
in the ternary topology and no boundedness are required of the set.
-/

namespace Erdos195.Stretch.Tree

def Capped (X : Set ℤ) := ∀ (k : ℕ) (r : ℤ), ∃ j : ℤ,
  ∀ x ∈ X, x%3^k = r → x/3^k%3 ≠ j%3

def Blank (e : Holes) (x : ℤ) := ∀ k, mark e x k = false

theorem capped_iff {X : Set ℤ} :
    Capped X ↔ ∃ e : Holes, ∀ x ∈ X, Blank e x := by
  constructor
  · intro h
    choose e he using h
    refine ⟨e,?_⟩
    intro x hx k
    simp [mark,he k _ x hx rfl]
  · rintro ⟨e,he⟩ k r
    refine ⟨e k r,?_⟩
    intro x hx hr
    have := he x hx k
    simpa [mark,hr] using this

variable {e : Holes} {R : RelationZ} {x y : ℤ} {X : Set ℤ}

theorem Blank.eq (hx : Blank e x) (hy : Blank e y) : trace e x = trace e y := by
  exact congrArg toLex (funext fun k => (hx k).trans (hy k).symm)

theorem Blank.min (hx : Blank e x) (y : ℤ) : trace e x ≤ trace e y := by
  apply le_of_not_gt
  rintro ⟨i,_,ht⟩
  change mark e y i < mark e x i at ht
  rw [hx] at ht
  revert ht
  cases mark e y i <;> decide

open Classical in
noncomputable def tie (X : Set ℤ) (R : RelationZ) : RelationZ := fun x y =>
  if x ∈ X then y ∉ X ∨ R x y else y ∉ X ∧ x < y

theorem tie_line (X : Set ℤ) (h : Line R) : Line (tie X R) where
  asymm := by
    intro x y he hf
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> simp [tie,hx,hy] at he hf
    · exact h.asymm he hf
    · exact lt_asymm he hf
  trans := by
    intro x y z he hf
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> by_cases hz : z ∈ X <;>
      simp [tie,hx,hy,hz] at he hf ⊢
    · exact h.trans he hf
    · exact lt_trans he hf
  total := by
    intro x y hn
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> simp [tie,hx,hy]
    · exact h.total hn
    · exact hn

/-- A common tail works simultaneously for every chronology on X.
The given order outside X is immaterial. -/
theorem free (hX : Capped X) :
    ∃ S : RelationZ, ∀ R : RelationZ, Line R → ∃ U : RelationZ,
      Line U ∧ Safe 0 U ∧
      (∀ x ∈ X, ∀ y ∈ X, U x y ↔ R x y) ∧
      (∀ x ∈ X, ∀ y ∉ X, U x y) ∧
      (∀ x ∉ X, ∀ y ∉ X, U x y ↔ S x y) := by
  obtain ⟨e,he⟩ := capped_iff.mp hX
  refine ⟨before e (· < ·),?_⟩
  intro R h
  refine ⟨before e (tie X R),line _ (tie_line X h),safe _ (tie_line X h),?_,?_,?_⟩
  · intro x hx y hy
    rw [before, (he x hx).eq (he y hy)]
    simp only [tie,hx,hy,↓reduceIte,not_true_eq_false,false_or]
    exact ⟨fun h => (h.resolve_left (lt_irrefl _)).2,fun h => Or.inr ⟨trivial,h⟩⟩
  · intro x hx y hy
    rcases (he x hx).min y |>.lt_or_eq with l|m
    · exact Or.inl l
    · exact Or.inr ⟨m,by simp [tie,hx,hy]⟩
  · intro x hx y hy
    simp only [before,tie,hx,hy,↓reduceIte,not_false_eq_true,true_and]

end Erdos195.Stretch.Tree
