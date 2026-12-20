import Erdos195.FC

/-!
# Periodic priorities and the reflection test

A label is a priority, smaller meaning earlier.  A binary palette reads
a finite number of low bits in a tree order and may tie adjacent leaves.
The reflection test does not require the auxiliary ranks to refine the
labels.  That refinement will be a consequence.
-/

namespace Erdos195.Palette

def Period (m : ℤ) (f : ℤ → ℕ) : Prop :=
  ∀ x y, m ∣ x-y → f x = f y

def part (j : ℕ) (f : ℤ → ℕ) : ℤ → ℕ := fun x => f (2*x+j)

def Before (f g : ℤ → ℕ) : Prop := ∀ x y, f x ≤ g y

def Split (f : ℤ → ℕ) : Prop :=
  Before (part 0 f) (part 1 f) ∨ Before (part 1 f) (part 0 f)

def Binary : ℕ → (ℤ → ℕ) → Prop
  | 0, f => ∀ x y, f x = f y
  | k+1, f => Split f ∧ Binary k (part 0 f) ∧ Binary k (part 1 f)

/-- A weak precedence `t u ≤ t v` constrains two reflected labels. -/
def Controls (f t : ℤ → ℕ) : Prop :=
  ∀ u v, t u ≤ t v → f u ≤ f (2*u-v) ∧ f (2*v-u) ≤ f v

variable {f t : ℤ → ℕ} {m : ℤ} {k : ℕ}

theorem Binary.split (h : Binary k f) : Split f := by
  cases k with
  | zero => exact Or.inl (fun _ _ => le_of_eq (h _ _))
  | succ k => exact h.1

theorem Period.child (h : Period (2*m) f) (j : ℕ) : Period m (Palette.part j f) := by
  rintro x y ⟨z,hz⟩
  apply h
  refine ⟨z,?_⟩
  rw [mul_assoc,← hz]
  ring

theorem Controls.child (h : Controls f t) (j : ℕ) :
    Controls (Palette.part j f) (Palette.part j t) := by
  intro u v ht
  have hw := h (2*u+j) (2*v+j) ht
  unfold Palette.part
  rwa [show 2*(2*u-v)+(j:ℤ) = 2*(2*u+j)-(2*v+j) by omega,
    show 2*(2*v-u)+(j:ℤ) = 2*(2*v+j)-(2*u+j) by omega]

theorem least {P : ℤ → Prop} (h : ∃ x, P x) (t : ℤ → ℕ) :
    ∃ x, P x ∧ ∀ y, P y → t x ≤ t y := by
  classical
  have he : ∃ n, ∃ x, P x ∧ t x = n := by
    obtain ⟨x,hx⟩ := h
    exact ⟨t x,x,hx,rfl⟩
  obtain ⟨x,hx,ht⟩ := Nat.find_spec he
  refine ⟨x,hx,fun y hy => ?_⟩
  rw [ht]
  exact Nat.find_min' he ⟨y,hy,rfl⟩

theorem Controls.centre (h : Controls f t) (k : ℕ) (hk : ∃ x, k ≤ f x) :
    ∃ u, k ≤ f u ∧ ∀ x, k ≤ f x → k ≤ f (2*u-x) := by
  obtain ⟨u,hu,hw⟩ := least hk t
  exact ⟨u,hu,fun x hx => hu.trans (h u x (hw x hx)).1⟩

theorem Controls.root (h : Controls f t) :
    ∃ u, (∀ x, f u ≤ f x) ∧ ∀ x, f (2*x-u) ≤ f x := by
  obtain ⟨u,_,hw⟩ := least (P := fun _ => True) ⟨0,trivial⟩ t
  refine ⟨u,fun x => ?_,fun x => (h u x (hw x trivial)).2⟩
  simpa only [sub_sub_cancel] using (h u (2*u-x) (hw _ trivial)).1

end Erdos195.Palette
