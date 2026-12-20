import Erdos195.Stretch

/-!
# Lifting a comparison order through the survivor map

A nonzero step modulo three visits all colours and returns to the
first. Putting the discarded colour last forbids such a four.
A surviving step shrinks by exactly the factor 2/3.
-/

namespace Erdos195.Stretch

def pref : Preference := fun _ _ => 0

def Safe (k : ℕ) (R : RelationZ) :=
  ∀ x y, (2:ℤ)^k ∣ y-x → R x y → R y (2*y-x) → R (2*y-x) (3*y-2*x) → False

def pack (R : RelationZ) : RelationZ := fun x y =>
  if x%3 = 2 then y%3 = 2 ∧ code pref x < code pref y
  else y%3 = 2 ∨ R (down x) (down y)

variable {R : RelationZ} {x y : ℤ}

theorem order (h : Line R) : Line (pack R) where
  asymm := by
    intro x y he hf
    by_cases hx : x%3 = 2 <;> by_cases hy : y%3 = 2 <;>
      simp [pack,hx,hy] at he hf
    · exact lt_asymm he hf
    · exact h.asymm he hf
  trans := by
    intro x y z he hf
    by_cases hx : x%3 = 2 <;> by_cases hy : y%3 = 2 <;> by_cases hz : z%3 = 2 <;>
      simp [pack,hx,hy,hz] at he hf ⊢
    · exact he.trans hf
    · exact h.trans he hf
  total := by
    intro x y hn
    by_cases hx : x%3 = 2 <;> by_cases hy : y%3 = 2 <;>
      simp [pack,hx,hy]
    · exact lt_or_gt_of_ne ((code_injective pref).ne hn)
    · apply h.total
      exact fun he => hn (by rw [← up_down hx, he, up_down hy])

theorem pack_up (R : RelationZ) (i j : ℤ) : pack R (up i) (up j) ↔ R i j := by
  simp [pack, up_keep]

theorem last (h : pack R x y) (hx : x%3 = 2) : y%3 = 2 := by
  rw [pack, ite_eq_left hx] at h
  exact h.1

theorem cancel_three (k : ℕ) {a : ℤ} (h : (2:ℤ)^k ∣ 3*a) : (2:ℤ)^k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨v,hv⟩ := h
    rw [pow_succ',mul_assoc] at hv
    have hu := ih (a := a/2) ⟨v,by omega⟩
    obtain ⟨w,hw⟩ := hu
    exact ⟨w,by rw [pow_succ',mul_assoc]; omega⟩

theorem descend (k : ℕ) (h : Safe (k+1) R) : Safe k (pack R) := by
  intro x y hd ha hb hc
  have he : x%3 = y%3 := by
    have h₁ := last ha
    have h₂ := last hb
    have h₃ := last hc
    have hz : (2*y-x) % 3 = (2*(y%3)-x%3) % 3 := by
      rw [Int.sub_emod,Int.mul_emod,Int.sub_emod (2*(y%3)),Int.mul_emod (2:ℤ) (y%3)]
      simp
    have hw : (3*y-2*x)%3 = x%3 := by omega
    rw [hz] at h₂ h₃
    rw [hw] at h₃
    have ax : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
    have ay : y%3 = 0 ∨ y%3 = 1 ∨ y%3 = 2 := by omega
    revert h₁ h₂ h₃
    rcases ax with a|a|a <;> rcases ay with b|b|b <;> rw [a,b] <;> decide
  have hu : (2*y-x)%3 = x%3 := by omega
  have hv : (3*y-2*x)%3 = x%3 := by omega
  by_cases hx : x%3 = 2
  · have hy : y%3 = 2 := he.symm.trans hx
    rw [pack, ite_eq_left hx] at ha
    rw [pack, ite_eq_left hy] at hb
    exact binary_no_three ha.2 hb.2
  have hy : y%3 ≠ 2 := by omega
  have hz : (2*y-x)%3 ≠ 2 := by omega
  have hw : (3*y-2*x)%3 ≠ 2 := by omega
  simp only [pack, hx, hy, hz, hw, ↓reduceIte, false_or] at ha hb hc
  have step₁ : down (2*y-x) = 2*down y-down x := by unfold down; omega
  have step₂ : down (3*y-2*x) = 3*down y-2*down x := by unfold down; omega
  rw [step₁] at hb hc
  rw [step₂] at hc
  apply h _ _ _ ha hb hc
  have hs : y-x = 3*(y/3-x/3) := by omega
  rw [hs] at hd
  obtain ⟨u,hu⟩ := cancel_three k hd
  exact ⟨u,by rw [pow_succ',mul_assoc]; unfold down; omega⟩

def stack : ℕ → RelationZ → RelationZ
  | 0, R => R
  | k+1, R => pack (stack k R)

theorem stack_line (h : Line R) (k : ℕ) : Line (stack k R) := by
  induction k with
  | zero => exact h
  | succ k ih => exact order ih

theorem stack_safe (k j : ℕ) (h : Safe (j+k) R) : Safe j (stack k R) := by
  induction k generalizing j with
  | zero => exact h
  | succ k ih =>
    exact descend j (ih (j+1) (by rwa [show j+1+k = j+(k+1) by omega]))

theorem in_stack (k : ℕ) (R : RelationZ) (i j : ℤ) :
    stack k R (spread k i) (spread k j) ↔ R i j := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stack,spread,spread,pack_up,ih]

theorem lead (k : ℕ) (R : RelationZ) (i x : ℤ)
    (hx : ∀ j, spread k j ≠ x) : stack k R (spread k i) x := by
  induction k generalizing x with
  | zero => exact (hx x rfl).elim
  | succ k ih =>
    rw [stack,spread,pack,ite_eq_right (up_keep _),down_up]
    by_cases he : x%3 = 2
    · exact Or.inl he
    · refine Or.inr (ih _ (fun j hj => hx j ?_))
      rw [spread,hj,up_down he]

end Erdos195.Stretch
