import Erdos195.Gate

/-!
# Ordered variable-depth binary cells

A layout consumes heights from [lo,hi) within a binary subtree rooted
at depth t. The losing edge goes to the lower heights. The extra law P
controls the information retained about a tie between two inputs.
-/

namespace Erdos195.Thin.Coding

open Ray

abbrev Law := Preference → ℤ → ℕ → ℕ → Prop

structure Layout (P : Law) (t lo hi : ℕ) where
  run : Preference → ℤ → ℕ
  range : ∀ e x, lo ≤ run e x ∧ run e x < hi
  bottom : ∀ {e x}, (∀ j, t ≤ j → key e x j = true) → run e x = lo
  mono : ∀ {k e x y}, Split k x y → t ≤ k → code e x < code e y → run e y ≤ run e x
  lock : ∀ {k e x y}, Split k x y → t ≤ k → run e x = run e y → P e x (run e x) k
  copy : ∀ {k e x y z}, Split k x y → t ≤ k → run e x = run e y →
    Split k x z → run e x = run e z

namespace Layout

variable {P Q : Law} {t lo m hi : ℕ}

def leaf (hlt : lo < hi) (h : ∀ e x k, t ≤ k → P e x lo k) : Layout P t lo hi where
  run := fun _ _ => lo
  range := fun _ _ => ⟨le_rfl,hlt⟩
  bottom := fun _ => rfl
  mono := fun _ _ _ => le_rfl
  lock := fun _ ht _ => h _ _ _ ht
  copy := fun _ _ _ _ => rfl

def change (A : Layout P t lo hi) (h : ∀ {e x k}, P e x (A.run e x) k → Q e x (A.run e x) k) :
    Layout Q t lo hi :=
  ⟨A.run,A.range,A.bottom,A.mono,fun s ht he => h (A.lock s ht he),A.copy⟩

/-- Concatenation is ordered: lower heights are spent on the right
(disfavoured) branch, higher ones on the left. -/
def join (R : Layout P (t+1) lo m) (L : Layout P (t+1) m hi) : Layout P t lo hi where
  run := fun e x => if key e x t then R.run e x else L.run e x
  range := by
    intro e x
    have := R.range e x
    have := L.range e x
    split <;> omega
  bottom := by
    intro e x hx
    rw [ite_eq_left (hx t le_rfl)]
    exact R.bottom (fun j hj => hx j (by omega))
  mono := by
    intro k e x y s ht h
    rcases ht.eq_or_lt with hh | hh
    · subst k
      obtain ⟨hx,hy⟩ := split_bits s h
      rw [hx,hy]
      exact ((R.range e y).2.trans_le (L.range e x).1).le
    rw [bits_below s e hh]
    split
    · exact R.mono s hh h
    · exact L.mono s hh h
  lock := by
    intro k e x y s ht he
    rcases ht.eq_or_lt with hh | hh
    · subst k
      rcases code_cases s.ne e with h | h
      · obtain ⟨hx,hy⟩ := split_bits s h
        rw [hx,hy] at he
        exact (((R.range e y).2.trans_le (L.range e x).1).ne he.symm).elim
      · obtain ⟨hy,hx⟩ := split_bits s.symm h
        rw [hx,hy] at he
        exact (((R.range e x).2.trans_le (L.range e y).1).ne he).elim
    rw [bits_below s e hh] at he ⊢
    split_ifs at he ⊢
    · exact R.lock s hh he
    · exact L.lock s hh he
  copy := by
    intro k e x y z s ht he u
    rcases ht.eq_or_lt with hh | hh
    · subst k
      rcases code_cases s.ne e with h | h
      · obtain ⟨hx,hy⟩ := split_bits s h
        rw [hx,hy] at he
        exact (((R.range e y).2.trans_le (L.range e x).1).ne he.symm).elim
      · obtain ⟨hy,hx⟩ := split_bits s.symm h
        rw [hx,hy] at he
        exact (((R.range e x).2.trans_le (L.range e y).1).ne he).elim
    rw [← bits_below s e hh] at he
    rw [← bits_below u e hh]
    split_ifs at he ⊢
    · exact R.copy s hh he u
    · exact L.copy s hh he u

end Layout

end Erdos195.Thin.Coding
