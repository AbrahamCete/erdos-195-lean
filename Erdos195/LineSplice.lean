import Erdos195.RayOrder

/-!
# Splicing two arbitrary orders across a common interval

Match on the overlap suffices. Outside the overlap there is no
prescribed relative order. We put a right-only point before a left-only
point unless an element of the overlap forces the other comparison.
-/

namespace Erdos195.Line

variable {R S : RelationZ} {a b x y z : ℤ}

private def across (R S : RelationZ) (a b x y : ℤ) :=
  ∃ i : ℤ, a ≤ i ∧ i ≤ b ∧ (x = i ∨ R x i) ∧ S i y

private def join (R S : RelationZ) (a b : ℤ) : RelationZ := fun x y =>
  if x ≤ b then
    if y ≤ b then R x y else across R S a b x y
  else
    if y ≤ b then ¬across R S a b y x else S x y

private theorem down (h : Line R) (e : R x y) (f : across R S a b y z) :
    across R S a b x z := by
  obtain ⟨i,hi,hb,hy,hs⟩ := f
  refine ⟨i,hi,hb,.inr ?_,hs⟩
  rcases hy with rfl|hy
  · exact e
  exact h.trans e hy

private theorem up (h : Line S) (e : across R S a b x y) (f : S y z) :
    across R S a b x z := by
  obtain ⟨i,hi,hb,hx,hs⟩ := e
  exact ⟨i,hi,hb,hx,h.trans hs f⟩

private theorem linear (h : Line R) (k : Line S) (a b : ℤ) : Line (join R S a b) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    by_cases hx : x ≤ b <;> by_cases hy : y ≤ b <;> simp only [join,hx,hy,↓reduceIte]
    · exact h.asymm
    · exact fun p q => q p
    · exact fun p q => p q
    · exact k.asymm
  · intro x y z
    by_cases hx : x ≤ b <;> by_cases hy : y ≤ b <;> by_cases hz : z ≤ b <;>
      simp only [join,hx,hy,hz,↓reduceIte]
    · exact h.trans
    · exact down h
    · intro p q
      have hn : x ≠ z := by rintro rfl; exact q p
      exact (h.total hn).resolve_right (fun r => q (down h r p))
    · exact up k
    · exact fun p q r => p (down h q r)
    · intro p q
      have hn : x ≠ z := by rintro rfl; exact p q
      exact (k.total hn).resolve_right (fun r => p (up k q r))
    · exact fun p q r => q (up k r p)
    · exact k.trans
  · intro x y hn
    by_cases hx : x ≤ b <;> by_cases hy : y ≤ b <;> simp only [join,hx,hy,↓reduceIte]
    · exact h.total hn
    · exact Classical.em _
    · exact (Classical.em _).symm
    · exact k.total hn

/-- Two strict linear orders agreeing on [a,b] have a common extension
of the first up to b and the second from a onward. -/
theorem splice (h : Line R) (k : Line S)
    (agree : ∀ i j, a ≤ i → i ≤ b → a ≤ j → j ≤ b → (R i j ↔ S i j)) :
    ∃ T : RelationZ, Line T ∧ (∀ i j, i ≤ b → j ≤ b → (R i j ↔ T i j)) ∧
      (∀ i j, a ≤ i → a ≤ j → (S i j ↔ T i j)) := by
  have cross (i j : ℤ) (hi : a ≤ i) (hb : i ≤ b) : S i j ↔ across R S a b i j := by
    refine ⟨fun p => ⟨i,hi,hb,.inl rfl,p⟩,?_⟩
    rintro ⟨z,hz,hz',rfl|r,q⟩
    · exact q
    exact k.trans ((agree i z hi hb hz hz').mp r) q
  refine ⟨_,linear h k a b,fun i j hi hj => by simp [join,hi,hj],?_⟩
  intro i j hi hj
  by_cases hx : i ≤ b <;> by_cases hy : j ≤ b <;> simp only [join,hx,hy,↓reduceIte]
  · exact (agree i j hi hx hj hy).symm
  · exact cross i j hi hx
  · rw [k.flip (show j ≠ i by omega),cross j i hj hy]

end Erdos195.Line
