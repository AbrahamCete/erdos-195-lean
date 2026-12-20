import Erdos195.Binary
import Mathlib.Data.Nat.Log

/-!
# A signed mantissa order

The outer comparison uses a repeating table of 32 cells per pair of
octaves. Ties use a low-bit code, with one exceptional bit per tier.
All arithmetic in the finite part of the proof uses the very same
definitions as the infinite order.
-/

namespace Erdos195.Mantissa

/-- Distance from the central pair, so that reflection is `x ↦ -1-x`. -/
def mag (x : ℤ) := if x < 0 then (-1-x).toNat else x.toNat

def signBit (x : ℤ) : ℕ := if x < 0 then 1 else 0

def tier (m : ℕ) := m.log2 / 2

def width (m : ℕ) := 2 ^ (m.log2 - 4)

def head (m : ℕ) := m / width m

def cell (m : ℕ) := (m.log2 % 2)*16 + head m % 16

/-- A base-32 table, low digit first. -/
def slot (i : ℕ) :=
  102777581013112345034932928778046401554137349917 / 32^i % 32

/-- Pack the full cell index for the tie rule, not just its priority. -/
def ticket (m s : ℕ) :=
  2048*tier m + 64*slot (cell m) + 2*cell m + s

def stamp (x : ℤ) := ticket (mag x) (signBit x)

def fav (a k : ℕ) : ℤ :=
  ↑((1 + a%2 + a/2%2 + (if 2*(a/2048) = k+5 then 1 else 0))%2)

def pref (a : ℕ) : Preference := fun k _ => fav a k

def edge (k : ℕ) (x y : ℤ) : Bool :=
  let a := stamp x
  let b := stamp y
  decide (a < b) || (decide (a = b) && decide (x / 2^k % 2 = fav a k))

/-- The three comparisons cannot be constant (in either direction). -/
def bend (k : ℕ) (a b c d : ℤ) : Bool :=
  let i := edge k a b
  let j := edge k b c
  let l := edge k c d
  (i != j) || (j != l)

theorem mag_bounds (x : ℤ) :
    -(mag x : ℤ)-1 ≤ x ∧ x ≤ (mag x : ℤ) ∧ x.natAbs ≤ mag x + 1 ∧ mag x ≤ x.natAbs := by
  unfold mag
  split <;> omega

theorem mag_lt {x : ℤ} {b : ℕ} : mag x < b ↔ -(b:ℤ) ≤ x ∧ x < b := by
  unfold mag
  split <;> omega

theorem cell_lt (m : ℕ) : cell m < 32 := by unfold cell; omega

theorem ticket_tier {m s : ℕ} (hs : s ≤ 1) : ticket m s / 2048 = tier m := by
  have ha := cell_lt m
  have hb : slot (cell m) < 32 := Nat.mod_lt _ (by decide)
  unfold ticket
  omega

theorem tier_stamp (x : ℤ) : stamp x / 2048 = tier (mag x) :=
  ticket_tier (by unfold signBit; split <;> omega)

theorem tier_lt {m n : ℕ} (hn : 0 < n) : tier m < n ↔ m < 4^n := by
  by_cases hm : m = 0
  · subst m
    have hz : tier 0 = 0 := by decide
    simp [hz, hn, show 0 < (4:ℕ)^n by positivity]
  rw [show (4:ℕ)^n = 2^(2*n) by rw [pow_mul]; rfl, ← Nat.log2_lt hm]
  unfold tier
  omega

theorem small_tier (m : ℕ) : tier m < 2 ↔ m < 16 := tier_lt (by decide)
theorem next_tier (m : ℕ) : tier m < 3 ↔ m < 64 := tier_lt (by decide)

theorem stamp_lt_of_tier {x y : ℤ} (h : tier (mag x) < tier (mag y)) :
    stamp x < stamp y := by
  rw [← tier_stamp, ← tier_stamp] at h
  omega

theorem edge_high {k : ℕ} {x y : ℤ} (h : stamp x < stamp y) : edge k x y = true := by
  simp [edge, h]

theorem edge_low {k : ℕ} {x y : ℤ} (h : stamp y < stamp x) : edge k x y = false := by
  simp [edge, not_lt_of_ge h.le, h.ne']

theorem edge_tie {k : ℕ} {x y : ℤ} (h : stamp x = stamp y) :
    edge k x y = decide (x / 2^k % 2 = fav (stamp x) k) := by
  simp [edge, h]

theorem fav_bit (a k : ℕ) : fav a k = 0 ∨ fav a k = 1 := by unfold fav; omega

end Erdos195.Mantissa
