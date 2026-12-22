import Erdos195.CraneLane

/-! # Filling the gaps of an invariant ternary mask -/

namespace Erdos195.Crane
open Erdos195.Cable Finset

/-- Bounded retraction to the live endpoints. Small sites are immaterial. -/
structure Project (P : ℕ → Prop) (D : ℕ) (f : ℕ → ℕ) : Prop where
  low : ∀ m, f m ≤ m
  close : ∀ m, m < f m+D
  live : ∀ m, D ≤ m → P (f m)
  fixes : ∀ m, P m → f m = m

variable {s : Finset ℕ} {P : ℕ → Prop} {A f : ℕ → ℕ} {D : ℕ}

theorem retraction (a : Start s) (j : ℕ) :
    ∃ f, Project (fun m => Live s j m) (3^j) f := by
  classical
  obtain ⟨q,g,_⟩ := a
  let D := 3^j
  have p : 0 < D := by unfold D;positivity
  let f (m : ℕ) := if Live s j m then m else m-(m+q)%D
  refine ⟨f,fun m => ?_,fun m => ?_,fun m b => ?_,fun m h => ite_eq_left h⟩
  · unfold f;split <;> omega
  · have := Nat.mod_lt (m+q) p
    change m < f m+D
    unfold f;split <;> omega
  by_cases h : Live s j m
  · rwa [show f m=m from ite_eq_left h]
  show Live s j (f m)
  convert (fixed g j).shift ↑((m+q)/D) using 1
  have e := Nat.mod_add_div (m+q) D
  have := Nat.mod_lt (m+q) p
  rw [show f m=m-(m+q)%D from ite_eq_right h,show (3:ℤ)^j=↑D by unfold D;norm_cast,
    ← Nat.cast_mul]
  change D ≤ m at b
  omega

/-- Refine ties after pulling a clock back to the full spatial interval. -/
def clock (A f : ℕ → ℕ) (D y : ℕ) := A (f y)*D + (y-f y)

theorem Project.cut (g : Project P D f) (A : ℕ → ℕ) (y T : ℕ) :
    T*D ≤ clock A f D y ↔ T ≤ A (f y) := by
  unfold clock
  constructor
  · intro l
    by_contra! h
    have e := Nat.mul_le_mul_right D (show A (f y)+1 ≤ T from h)
    rw [add_mul,one_mul] at e
    have := g.close y
    have := g.low y
    omega
  intro l
  exact le_add_right (Nat.mul_le_mul_right D l)

theorem Project.inj (g : Project P D f) (a : Function.Injective A) :
    Function.Injective (clock A f D) := by
  intro m n e
  have v : ∀ T, T ≤ A (f m) ↔ T ≤ A (f n) := fun T => by
    rw [←g.cut,←g.cut,e]
  have z : f m = f n := a (le_antisymm ((v _).mp le_rfl) ((v _).mpr le_rfl))
  unfold clock at e
  rw [z] at e
  have := g.low m
  have := g.low n
  omega

end Erdos195.Crane
