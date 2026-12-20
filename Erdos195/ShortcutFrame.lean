import Erdos195.Climb

/-!
# Weighted shortcuts on a 49-point grid

All estimates are one-sided. If q(j) ≤ q(i), going from i to j costs
nothing. Otherwise we may pay k thousandths of the test gain for that
gap, provided k/1000 is at least the square root of the relative length.
No bound on downward jumps, injectivity, or reverse pattern is needed.
-/

namespace Erdos195.Shortcut

def Safe (q : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i h, i+3*h ≤ n → q i < q (i+h) → q (i+h) < q (i+2*h) →
    q (i+2*h) < q (i+3*h) → False

/-- A forbidden large gain. The gap hypothesis never uses the entire grid. -/
structure Frame where
  q : ℕ → ℕ
  z : ℕ
  safe : Safe q 48
  pay : ∀ i j k : ℕ, i ≤ j ∧ j ≤ 48 ∧ j-i < 48 ∧ 1000000*(j-i) ≤ 48*k^2 →
    1000*q j ≤ 1000*q i + k*z
  over : 1000*q 0 + 999*z < 1000*q 48

namespace Frame

variable (f : Frame)

def Spent (i k : ℕ) : Prop := 1000*f.q i ≤ 1000*f.q 0 + k*f.z

theorem start : f.Spent 0 0 := by simp [Spent]

theorem step {i j l m : ℕ} (a : f.Spent i m) (b : f.q l ≤ f.q j) (k : ℕ)
    (h : i ≤ j ∧ j ≤ 48 ∧ j-i < 48 ∧ 1000000*(j-i) ≤ 48*k^2) :
    f.Spent l (m+k) := by
  have hh := f.pay i j k h
  unfold Spent at *
  rw [add_mul]
  omega

theorem finish {i m : ℕ} (a : f.Spent i m) (k : ℕ)
    (h : (i ≤ 48 ∧ 48 ≤ 48 ∧ 48-i < 48 ∧ 1000000*(48-i) ≤ 48*k^2) ∧ m+k ≤ 999) :
    False := by
  have hh := f.pay i 48 k h.1
  have hp := Nat.mul_le_mul_right f.z h.2
  rw [add_mul] at hp
  have hq := f.over
  unfold Spent at a
  omega

end Frame
end Erdos195.Shortcut
