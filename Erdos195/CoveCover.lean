import Erdos195.CoveCode

/-! # Every rank gap of an inversion is covered by monotone triples -/

namespace Erdos195.Cove
open Erdos195.Gale Finset

/-- A monotone triple in the window, written in increasing time order.
The spatial difference may have either sign. -/
def Spanned (p : Ranking) (l r : ℤ) (T : ℕ) :=
  ∃ x y z : ℤ, Inside l r x ∧ Inside l r y ∧ Inside l r z ∧
    x+z=2*y ∧ p x < p y ∧ p y < p z ∧ p x < T ∧ T ≤ p z

variable {p : Ranking} {l r a b x y : ℤ} {T : ℕ}

theorem field (hp : Function.Injective p) (h : FourFree p) (g : ¬Spanned p l r T) :
    Field p T l r := by
  refine ⟨hp,?_,?_⟩
  · intro i j k m _ _ _ _ f₀ f₁ hi hj hk
    rw [show m = 3*j-2*i by omega,show k = 2*j-i by omega] at hk
    rw [show k = 2*j-i by omega] at hj
    exact h i j hi hj hk
  intro i j k h₀ h₁ h₂ e u v
  by_cases f : p i < T
  · have t : p k < T := by
      by_contra! h'
      exact g ⟨i,j,k,h₀,h₁,h₂,e,u,v,f,h'⟩
    simp [paint,f,t]
  simp [paint,f,show ¬ p k < T by omega]

/-- Every gap between two inverted sites is covered, including each
intervening timestamp even if the ranking is not onto. -/
theorem cover (hp : Function.Injective p) (h : FourFree p) (c : Core l r a b) :
    ∃ e : Preference, ∀ {x y : ℤ}, Inside a b x → Inside a b y →
      code e y < code e x → ∀ {T : ℕ}, p x < T → T ≤ p y → Spanned p l r T := by
  obtain ⟨e,g⟩ := interpolate p c
  refine ⟨e,?_⟩
  intro x y hx hy he T ex ey
  by_contra hn
  exact lt_asymm he (g hx hy ⟨T,field hp h hn,ex,ey⟩)

end Erdos195.Cove
