import Erdos195.StretchShadow

/-!
# Sharpness for every window length at once

The inverse to the survivor map on half-open intervals is the iterated
ceiling map. This gives both exact counts and the extremal lower bound.
-/

namespace Erdos195.Stretch.Tree

def count : ℕ → ℤ → ℤ
  | 0, x => x
  | k+1, x => count k (down x)

theorem adjoint (k : ℕ) (x i : ℤ) : count k x ≤ i ↔ x ≤ spread k i := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [count,spread,ih]
    unfold down up
    omega

theorem jump (k : ℕ) (x : ℤ) :
    count k (x+1)-count k x = hit (Set.range (spread k)) x := by
  induction k generalizing x with
  | zero => simp [count,hit,spread]
  | succ k ih =>
    rw [count,count]
    by_cases hx : x%3 = 2
    · have h : x ∉ Set.range (spread (k+1)) := by
        rintro ⟨i,rfl⟩
        exact up_keep _ hx
      rw [show down (x+1) = down x by unfold down; omega,sub_self]
      simp [hit,h]
    · have h : x ∈ Set.range (spread (k+1)) ↔ down x ∈ Set.range (spread k) := by
        constructor
        · rintro ⟨i,rfl⟩
          exact ⟨i,(down_up _).symm⟩
        · rintro ⟨i,hi⟩
          exact ⟨i,by rw [spread,hi,up_down hx]⟩
      rw [show down (x+1) = down x+1 by unfold down; omega,ih]
      by_cases he : x ∈ Set.range (spread (k+1))
      · simp [hit,he,h.mp he]
      · simp [hit,he,mt h.mpr he]

theorem exact_count (k : ℕ) (x : ℤ) (n : ℕ) :
    tally (Set.range (spread k)) x n = count k (x+n)-count k x := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,ih,← jump,Nat.cast_succ,← add_assoc]
    omega

theorem count_down (k : ℕ) (x : ℤ) : count (k+1) x = down (count k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (down x)

theorem reflected (k : ℕ) (x : ℤ) : worst k x = -count k (-x) := by
  induction k with
  | zero => simp [worst,count]
  | succ k ih =>
    rw [worst,ih,count_down]
    unfold down
    omega

theorem dense (k : ℕ) (x : ℤ) (n : ℕ) :
    worst k n ≤ tally (Set.range (spread k)) x n := by
  rw [exact_count]
  induction k with
  | zero => simp [worst,count]
  | succ k ih =>
    rw [worst,count_down,count_down]
    unfold down
    omega

theorem minimum (k : ℕ) (n : ℕ) :
    tally (Set.range (spread k)) (-n) n = worst k n := by
  rw [exact_count,neg_add_cancel,reflected]
  have hz : count k 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [count_down,ih]; rfl
  rw [hz,zero_sub]

theorem positive_iff (k : ℕ) (n : ℤ) : 0 < worst k n ↔ gap k ≤ n := by
  rw [reflected]
  have h := adjoint k (-n) (-1)
  unfold gap
  omega

/-- Sharp local density, simultaneously in n. The competing set need
not be periodic; it need only omit one child at each of the first k levels. -/
theorem minimax (k : ℕ) :
    (∀ X : Set ℤ, Trim k X → ∀ (a : ℤ) (n : ℕ),
      ∃ b : ℤ, a ≤ b ∧ b < a+3^k ∧ tally X b n ≤ worst k n) ∧
    ∃ S : Set ℤ, Trim k S ∧ ∀ n : ℕ, tally S (-n) n = worst k n ∧
      ∀ a : ℤ, worst k n ≤ tally S a n :=
  ⟨fun _ h => sparse h,Set.range (spread k),fun _ h => early h,
    fun n => ⟨minimum k n,fun a => dense k a n⟩⟩

end Erdos195.Stretch.Tree
