import Erdos195.Prefix

/-!
# An unrestricted tree of two-way dispatchers

Each state has a strictly increasing list of slots for each child.
The two lists are disjoint, but need not cover the parent clock.
Crucially we allow an arbitrary finite seed time for local coordinate
zero; it need not precede the other entries of its row.
-/

namespace Erdos195.Loom

abbrev Bit (j : ℤ) := j = 0 ∨ j = 1

structure Machine (ι : Type) where
  go : ι → ℤ → ι
  slot : ι → ℤ → ℕ → ℕ
  seed : ι → ℕ
  keep (a : ι) : slot a 0 (seed (go a 0)) = seed a
  strict (a : ι) {j : ℤ} : Bit j → StrictMono (slot a j)
  separate (a : ι) {i j : ℤ} : Bit i → Bit j → i ≠ j →
    ∀ x y, slot a i x ≠ slot a j y

/-- Coordinate −1 descends to 1 before the final step to 0. -/
def weight (x : ℤ) := 2*x.natAbs + if x < 0 then 1 else 0

def tail (x : ℤ) := -(x/2)

theorem falls {x : ℤ} (h : x ≠ 0) : weight (tail x) < weight x := by
  unfold weight tail
  split_ifs <;> omega

theorem bit (x : ℤ) : Bit (x%2) := by unfold Bit; omega

theorem recover (x : ℤ) : x%2 - 2*tail x = x := by unfold tail; omega

namespace Machine
variable {ι : Type} (s : Machine ι)

/-- The clock is evaluated on finitely many bits without a limit hypothesis. -/
def rank (a : ι) (x : ℤ) : ℕ :=
  if _e : x = 0 then s.seed a
  else s.slot a (x%2) (rank (s.go a (x%2)) (tail x))
termination_by weight x
decreasing_by exact falls (by assumption)

theorem zero (a : ι) : s.rank a 0 = s.seed a := by rw [rank]; simp

theorem unfold_rank (a : ι) (x : ℤ) :
    s.rank a x = s.slot a (x%2) (s.rank (s.go a (x%2)) (tail x)) := by
  by_cases h : x = 0
  · subst x
    rw [show (0%2:ℤ) = 0 by decide, show tail 0 = 0 by decide, zero, zero, s.keep]
  · rw [rank]; simp [h]

theorem lift (a : ι) {j : ℤ} (g : Bit j) (x : ℤ) :
    s.rank a (j-2*x) = s.slot a j (s.rank (s.go a j) x) := by
  unfold Bit at g
  rw [s.unfold_rank, show (j-2*x)%2 = j by omega,
    show tail (j-2*x) = x by unfold tail; omega]

theorem injective (a : ι) : Function.Injective (s.rank a) := by
  have aux (n : ℕ) (u : ι) (x y : ℤ) (b : weight x + weight y ≤ n)
      (e : s.rank u x = s.rank u y) : x = y := by
    induction n generalizing u x y with
    | zero =>
      unfold weight at b
      split_ifs at b <;> omega
    | succ n ih =>
      rw [s.unfold_rank u x, s.unfold_rank u y] at e
      by_cases w : x%2 = y%2
      · rw [← w] at e
        have h := (s.strict u (bit x)).injective e
        by_cases f : x = 0 ∧ y = 0
        · omega
        have z : weight (tail x) + weight (tail y) ≤ n := by
          by_cases i : x = 0
          · have := falls (x := y) (by omega)
            rw [i,show tail 0 = 0 by decide, show weight 0 = 0 by decide]
            omega
          have := falls i
          by_cases j : y = 0
          · rw [j,show tail 0 = 0 by decide, show weight 0 = 0 by decide]
            omega
          have := falls j
          omega
        have := ih _ _ _ z h
        have := recover x
        have := recover y
        omega
      exact (s.separate u (bit x) (bit y) w _ _ e).elim
  exact fun {x y} => aux _ a x y le_rfl

end Machine
end Erdos195.Loom
