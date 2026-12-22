import Erdos195.ReelModel

/-!
# Changing the direction independently at every depth

A true entry of a stream means that the next signed stride has the
opposite sign. Strides in a child are always read in its own coordinates.
-/

namespace Erdos195.Reel

abbrev Stream := ℕ → Bool

def tail (s : Stream) : Stream := fun k => s (k+1)

def side (s : Stream) : ℤ := if s 0 then -2 else 2

def cut (s : Stream) : ℕ → ℕ
  | 0 => 0
  | k+1 => (s 0).toNat + 2 * cut (tail s) k

def code (s : Stream) := cut s 5

theorem cut_lt (s : Stream) (k : ℕ) : cut s k < 2^k := by
  induction k generalizing s with
  | zero => simp [cut]
  | succ k ih =>
    have := ih (tail s)
    rw [cut, pow_succ]
    cases s 0 <;> simp <;> omega

theorem cut_half (s : Stream) (k : ℕ) : cut s (k+1) / 2 = cut (tail s) k := by
  rw [cut]
  cases s 0 <;> simp
  omega

theorem cut_turn (s : Stream) (k : ℕ) : turn (cut s (k+1)) = side s := by
  unfold turn side
  rw [cut]
  cases s 0 <;> simp

theorem cut_mod (s : Stream) (k : ℕ) : cut s (k+1) % (2^k) = cut s k := by
  have h : ∃ t, cut s (k+1) = cut s k + 2^k*t := by
    induction k generalizing s with
    | zero => exact ⟨cut s 1, by simp [cut]⟩
    | succ k ih =>
      obtain ⟨t,u⟩ := ih (tail s)
      exact ⟨t, by rw [cut, u, cut.eq_2 s k, pow_succ]; ring⟩
  obtain ⟨t,u⟩ := h
  rw [u, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (cut_lt s k)]

theorem code_lt (s : Stream) : code s < 32 := cut_lt s 5

theorem code_tail (s : Stream) : code (tail s) % 16 = code s / 2 := by
  rw [code, code, cut_half]
  exact cut_mod (tail s) 4

theorem code_side (s : Stream) : turn (code s) = side s := cut_turn s 4

def span (s : Stream) : ℕ → ℤ
  | 0 => 1
  | k+1 => side s * span (tail s) k

def base (s : Stream) : ℕ → ℤ
  | 0 => 0
  | k+1 => base s k + min 0 (span s k)

theorem span_abs (s : Stream) (k : ℕ) :
    span s k = 2^k ∨ span s k = -(2^k) := by
  induction k generalizing s with
  | zero => simp [span]
  | succ k ih =>
    rw [span, pow_succ]
    rcases ih (tail s) with h|h <;> rw [h] <;>
      unfold side <;> split <;> omega

theorem stride_cut (s : Stream) (L k : ℕ) (h : k ≤ L) :
    stride (cut s L) k = span s k := by
  induction k generalizing s L with
  | zero => rfl
  | succ k ih =>
    cases L with
    | zero => omega
    | succ L =>
      rw [stride, span, cut_turn, cut_half, ih (tail s) L (by omega)]

theorem low_cut (s : Stream) (L k : ℕ) (h : k ≤ L) :
    low (cut s L) k = base s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [low, base, stride_cut s L k (by omega), ih (by omega)]

theorem base_shift (s : Stream) (k : ℕ) :
    base s (k+1) = if s 0 then -2 * (base (tail s) k + 2^k - 1)
      else 2 * base (tail s) k := by
  induction k with
  | zero => simp [base, span]
  | succ k ih =>
    rw [base.eq_2 s (k+1), base.eq_2 (tail s) k, span, pow_succ, ih]
    have hp : (0 : ℤ) ≤ 2^k := pow_nonneg (by decide) k
    unfold side
    cases s 0 <;> rcases span_abs (tail s) k with h|h <;>
      simp only [h, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- Each row starts with its representative and one more signed stride.
Periods, queue lengths and even the size of the gaps between times are
unrestricted. -/
def Seeded (s : Stream) (p : Ranking) : Prop :=
  ∀ k r t, base s k ≤ r → r < base s k + 2^k → t ≠ 0 →
    Round p (span s k) r t

theorem Seeded.test {s : Stream} {p : Ranking} (a : Seeded s p) :
    Local p (code s) := by
  intro k r t l w g _ _
  unfold Valid code at w
  rw [low_cut s 5 k (by omega)] at w
  rw [code, stride_cut s 5 k (by omega)]
  exact a k r t w.1 w.2 g

theorem Seeded.down {s : Stream} {p : Ranking} (a : Seeded s p) :
    Seeded (tail s) (child p (code s)) := by
  intro k r t lo hi g
  have h : base s (k+1) ≤ 1 + side s*r ∧ 1 + side s*r < base s (k+1) + 2^(k+1) := by
    rw [base_shift, pow_succ]
    unfold side
    cases s 0 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have z := a (k+1) (1+side s*r) t h.1 h.2 g
  have e : 1+side s*r + span s (k+1)*t =
      1+side s*(r+span (tail s) k*t) := by rw [span]; ring
  have f : 1+side s*r + span s (k+1) =
      1+side s*(r+span (tail s) k) := by rw [span]; ring
  simp only [Round,e,f] at z
  simpa only [Round, child, code_side] using z

end Erdos195.Reel
