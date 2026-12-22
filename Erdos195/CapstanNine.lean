import Erdos195.FerryChart

/-!
# A two-colour three-term row in nine sites

The two colours will refer to two different pullback distances.
-/

namespace Erdos195.Capstan

def Run (L : ℕ → Prop) (i h : ℕ) : Prop := L i ∧ L (i+h) ∧ L (i+2*h)

theorem nine (L : ℕ → Prop) :
    ∃ i h, (1 ≤ i ∧ 1 ≤ h ∧ i+2*h ≤ 9) ∧
      (Run L i h ∨ Run (fun j => ¬L j) i h) := by
  by_contra v
  have a (i h : ℕ) (u : 1 ≤ i ∧ 1 ≤ h ∧ i+2*h ≤ 9) :
      ¬ ((L i ∧ L (i+h) ∧ L (i+2*h)) ∨
        (¬ L i ∧ ¬ L (i+h) ∧ ¬ L (i+2*h))) :=
    fun r => v ⟨i,h,u,r⟩
  have a11 := a 1 1 (by decide)
  have a21 := a 2 1 (by decide)
  have a31 := a 3 1 (by decide)
  have a41 := a 4 1 (by decide)
  have a51 := a 5 1 (by decide)
  have a61 := a 6 1 (by decide)
  have a71 := a 7 1 (by decide)
  have a12 := a 1 2 (by decide)
  have a22 := a 2 2 (by decide)
  have a32 := a 3 2 (by decide)
  have a42 := a 4 2 (by decide)
  have a52 := a 5 2 (by decide)
  have a13 := a 1 3 (by decide)
  have a23 := a 2 3 (by decide)
  have a33 := a 3 3 (by decide)
  have a14 := a 1 4 (by decide)
  clear a v
  norm_num at *
  by_cases b : L 1 <;> by_cases c : L 2 <;> by_cases d : L 3 <;> by_cases e : L 4 <;>
    by_cases f : L 5 <;> grind only

end Erdos195.Capstan
