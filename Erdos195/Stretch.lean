import Erdos195.RayOrder
import Erdos195.Binary

/-!
# An evenly spread family of ternary fronts

Delete every third survivor, always counting in increasing spatial order.
The surviving points are the iterates of x ↦ x + ⌊x/2⌋. Their chronologies
will be completely arbitrary on a whole period, not merely monotone.
-/

namespace Erdos195.Stretch

def up (x : ℤ) := x + x/2
def down (x : ℤ) := x - x/3

def spread : ℕ → ℤ → ℤ
  | 0, x => x
  | k+1, x => up (spread k x)

def gap (k : ℕ) := -spread k (-1)

theorem up_keep (x : ℤ) : up x % 3 ≠ 2 := by unfold up; omega
@[simp] theorem down_up (x : ℤ) : down (up x) = x := by unfold up down; omega
theorem up_down {x : ℤ} (h : x%3 ≠ 2) : up (down x) = x := by unfold up down; omega

theorem up_shift (x d : ℤ) : up (x+2*d) = up x + 3*d := by unfold up; omega

theorem mono (k : ℕ) : StrictMono (spread k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro i j hij
    have := ih hij
    simp only [spread, up]
    omega

@[simp] theorem zero (k : ℕ) : spread k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [spread, ih, up]

theorem period (k : ℕ) (i t : ℤ) :
    spread k (i+2^k*t) = spread k i + 3^k*t := by
  induction k generalizing t with
  | zero => simp [spread]
  | succ k ih =>
    rw [spread, spread, pow_succ, mul_assoc, ih,
      show (3:ℤ)^k*(2*t) = 2*(3^k*t) by ring, up_shift, pow_succ', mul_assoc]

@[simp] theorem end_point (k : ℕ) : spread k (2^k) = 3^k := by
  simpa using period k 0 1

theorem grow (k : ℕ) : gap (k+1) = gap k + (gap k + 1)/2 := by
  simp only [gap, spread, up]; omega

/-- This upper bound is attained between −1 and 0, hence also at the
right edge of each period. -/
theorem step (k : ℕ) (i : ℤ) : spread k (i+1) - spread k i ≤ gap k := by
  induction k with
  | zero => simp [gap, spread]
  | succ k ih => rw [grow,spread,spread]; unfold up; omega

theorem positive (k : ℕ) : 0 < gap k := by
  have := (mono k) (show (-1:ℤ) < 0 by decide)
  rw [zero] at this
  exact neg_pos.mpr this

theorem price (k : ℕ) : (2:ℤ)^k * (gap k + 1) ≤ 2 * 3^k := by
  induction k with
  | zero => simp [gap, spread]
  | succ k ih =>
    calc
      _ = (2:ℤ)^k * (2*(gap (k+1) + 1)) := by rw [pow_succ, mul_assoc]
      _ ≤ 2^k * (3*(gap k + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [grow]
        omega
      _ = 3*(2^k*(gap k + 1)) := by ring
      _ ≤ 3*(2*3^k) := mul_le_mul_of_nonneg_left ih (by decide)
      _ = 2*3^(k+1) := by ring

/-- Each gap in the entire integer line has a preceding survivor. -/
theorem predecessor (k : ℕ) (x : ℤ) :
    ∃ i : ℤ, spread k i < x ∧ x - spread k i ≤ gap k := by
  suffices ∃ i, spread k i < x ∧ x ≤ spread k (i+1) by
    obtain ⟨i,hi,hu⟩ := this
    exact ⟨i,hi,by have := step k i; omega⟩
  induction k generalizing x with
  | zero => exact ⟨x-1,by simp [spread],by simp [spread]⟩
  | succ k ih =>
    obtain ⟨i,hi,hj⟩ := ih ((2*x+2)/3)
    refine ⟨i,?_,?_⟩ <;> simp only [spread,up] <;> omega

end Erdos195.Stretch
