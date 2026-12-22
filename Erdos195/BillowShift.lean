import Erdos195.BillowFocus

/-!
# Each cyclic displacement offers a choice of two strides

Write the row length as m H. Rotate the next row by m u, where
1 ≤ u ≤ H. The resulting comparison uses just m u and m (H + u).
At least one must carry half the drop. No average over u is needed.
-/

namespace Erdos195.Billow

open Outward Finset

variable {p : Ranking} {T a L C H m u : ℕ}

/-- Old sites with a late translate. -/
def loss (p : Ranking) (T a L s : ℕ) :=
  (Ico a (a+L)).filter fun x : ℕ => p x < T ∧ T ≤ p (↑(x+s))

@[simp] theorem mem_loss {s x : ℕ} : x ∈ loss p T a L s ↔
    (a ≤ x ∧ x < a+L) ∧ p x < T ∧ T ≤ p (↑(x+s)) := by
  simp [loss]

theorem portion {b w : ℕ} (s : ℕ) (ab : a ≤ b) (be : b+w ≤ a+L) :
    mass p T b w ≤ mass p T (b+s) w + (loss p T a L s).card := by
  let f := fun i : ℕ => p (↑(b+i)) < T ∧ T ≤ p (↑(b+i+s))
  have sub : ((range w).filter f).card ≤ (loss p T a L s).card := by
    refine card_le_card_of_injOn (fun i => b+i) ?_ ?_
    · intro i hi
      obtain ⟨il,g⟩ := mem_filter.mp hi
      apply mem_loss.mpr
      dsimp
      exact ⟨⟨by omega,by have := mem_range.mp il; omega⟩,g⟩
    · exact fun _ _ _ _ e => Nat.add_left_cancel e
  apply le_trans _ (Nat.add_le_add_left sub _)
  rw [card_eq_sum_ones, sum_filter, mass, mass, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [show b+s+i = b+i+s by omega]
  split_ifs <;> omega

theorem Falls.shift (f : Falls p T a L C) (e : m*H = L) (hu : u ≤ H) :
    ∃ h, (h = u ∨ h = H+u) ∧ L < 2*C*(loss p T a L (m*h)).card := by
  let w := L - m*u
  have wu : w + m*u = L := Nat.sub_add_cancel (by rw [← e]; gcongr)
  have f₁ := portion (p := p) (T := T) (L := L) (a := a) (b := a)
    (w := w) (m*(H+u)) le_rfl (by omega)
  have f₂ := portion (p := p) (T := T) (L := L) (a := a) (b := a+w)
    (w := m*u) (m*u) (by omega) (by omega)
  rw [show a+w+m*u = a+L by omega] at f₂
  have g : mass p T a L ≤ mass p T (a+L) L +
      ((loss p T a L (m*u)).card + (loss p T a L (m*(H+u))).card) := by
    have r := mass_add p T a w (m*u)
    have s := mass_add p T (a+L) (m*u) w
    rw [wu] at r
    rw [Nat.add_comm (m*u), wu] at s
    rw [show a+m*(H+u) = a+L+m*u by rw [mul_add,e]; omega] at f₁
    omega
  by_contra! no
  unfold Falls at f
  have r := Nat.mul_le_mul_left C g
  linarith only [f,r,no u (.inl rfl),no (H+u) (.inr rfl)]

end Erdos195.Billow
