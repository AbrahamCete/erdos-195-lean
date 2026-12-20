import Erdos195.Mantissa

/-! # The finite base of the signed mantissa proof -/

namespace Erdos195.Mantissa

/-- At the smallest scales all four magnitudes must be at least 16.
At larger scales at most one point can be in that central interval. -/
def valid (k : ℕ) (a b c d : ℤ) : Prop :=
  5 ≤ k ∨ 16 ≤ mag a ∧ 16 ≤ mag b ∧ 16 ≤ mag c ∧ 16 ≤ mag d

instance (k : ℕ) (a b c d : ℤ) : Decidable (valid k a b c d) := by
  unfold valid
  infer_instance

def step (q : ℤ) (k : ℕ) := q * 2^k

def fence (k : ℕ) : ℤ := if k < 2 then 512 else 64

def localTest (q : ℤ) (k : ℕ) (a : ℤ) : Bool :=
  let b := a + step q k
  let c := b + step q k
  let d := c + step q k
  !decide (valid k a b c d) || bend k a b c d

def sweep : ℕ → ℤ → (ℤ → Bool) → Bool
  | 0, a, f => f a
  | n+1, a, f => sweep n a f && sweep n (a+2^n) f

theorem of_sweep {n : ℕ} {u x : ℤ} {f : ℤ → Bool}
    (h : sweep n u f = true) (h₁ : u ≤ x) (h₂ : x < u+2^n) : f x = true := by
  induction n generalizing u with
  | zero =>
    rw [show x = u by rw [pow_zero] at h₂; omega]
    exact h
  | succ n ih =>
    rw [sweep, Bool.and_eq_true] at h
    rw [pow_succ] at h₂
    rcases lt_or_ge x (u+2^n) with h' | h'
    · exact ih h.1 h₁ h'
    · exact ih h.2 h' (by omega)

def depth (k : ℕ) := if k < 2 then 11 else if k < 4 then 8 else if k < 6 then 9 else 10

def row (q : ℤ) (k : ℕ) : Bool :=
  sweep (depth k) (-fence k - 3*step q k) (localTest q k)

set_option maxHeartbeats 1600000 in
private theorem rows {q : ℤ} {k : ℕ} (hq : q = 1 ∨ q = 3) (hk : k ≤ 6) :
    row q k = true ∧ 2*fence k + 3*step q k ≤ 2^depth k := by
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hq with rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem finite_test {q : ℤ} {k : ℕ} (hq : q = 1 ∨ q = 3) (hk : k ≤ 6)
    (a b c d : ℤ) (hb : b = a + step q k) (hc : c = b + step q k) (hd : d = c + step q k)
    (ha : a < fence k) (hl : -fence k ≤ d) (hv : valid k a b c d) :
    bend k a b c d = true := by
  obtain ⟨hw, hu⟩ := rows hq hk
  unfold row at hw
  have ht := of_sweep hw (x := a) (by omega) (by omega)
  subst d c b
  simpa only [localTest, decide_eq_true hv, Bool.not_true, Bool.false_or] using ht

end Erdos195.Mantissa
