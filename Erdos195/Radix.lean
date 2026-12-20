import Erdos195.Mantissa

/-!
# Finite seedlings for recursively interleaved integer orders

The central interval of radius `R*L` can have an arbitrary prescribed
order, subject only to a cut at radius `R`. Beyond it, each shell has
`L` lanes. Each lane is a copy of the preceding shell, ordered by
Euclidean quotient. Reverse the lane order after each shell.
-/

namespace Erdos195.Radix
open Mantissa

structure Data where
  R : ℕ
  L : ℕ
  base : ℤ → ℕ
  lane : ℤ → ℕ

namespace Data

def radius (D : Data) (n : ℕ) := D.R * D.L^n
def limit (D : Data) (n : ℕ) := 2*D.radius n

def Shell (D : Data) (n : ℕ) (x : ℤ) :=
  D.radius n ≤ mag x ∧ mag x < D.radius (n+1)

def digit (D : Data) (n : ℕ) (x : ℤ) :=
  if n%2 = 0 then D.lane x else D.L-1-D.lane x

def gap (D : Data) (n : ℕ) := D.limit (n+1) - D.limit n

def block (D : Data) : ℕ → ℤ → ℕ
  | 0, x => D.base x
  | n+1, x => D.block n (x / D.L) + D.gap n * (D.digit n x + 1)

/-- The hypotheses on the lanes concern only one finite cyclic order.
The two successive comparison bits must be opposite for every nonzero
residue of the step. -/
structure Valid (D : Data) : Prop where
  start : 0 < D.R
  radix : 4 ≤ D.L
  bound : ∀ x, mag x < D.radius 1 → D.base x < D.limit 1
  inner : ∀ x, mag x < D.radius 1 → (D.base x < D.limit 0 ↔ mag x < D.radius 0)
  inj : ∀ x y, mag x < D.radius 1 → mag y < D.radius 1 → D.base x = D.base y → x = y
  range : ∀ x, D.lane x < D.L
  congr : ∀ x y, D.lane x = D.lane y ↔ x % D.L = y % D.L
  flip : ∀ x h : ℤ, h % D.L ≠ 0 → (D.lane x < D.lane (x+h) ↔
    D.lane (x+2*h) < D.lane (x+h))

variable {D : Data} (v : D.Valid)

theorem radius_succ (D : Data) (n : ℕ) : D.radius (n+1) = D.radius n * D.L := by
  unfold radius
  rw [pow_succ, mul_assoc]

theorem limit_succ (D : Data) (n : ℕ) : D.limit (n+1) = D.limit n * D.L := by
  unfold limit
  rw [radius_succ, mul_assoc]

namespace Valid

include v

theorem pos : 0 < D.L := lt_of_lt_of_le (by decide) v.radix

theorem posInt : (0:ℤ) < D.L := by exact_mod_cast v.pos

theorem rad_mono : StrictMono D.radius := by
  intro i j h
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (lt_of_lt_of_le (by decide) v.radix)
    h) v.start

theorem lim_mono : StrictMono D.limit := by
  intro i j h
  exact Nat.mul_lt_mul_of_pos_left (v.rad_mono h) (by decide)

theorem mag_lt_div (x : ℤ) (n : ℕ) :
    mag (x/D.L) < D.radius n ↔ mag x < D.radius (n+1) := by
  rw [mag_lt, mag_lt, radius_succ, Int.le_ediv_iff_mul_le v.posInt,
    Int.ediv_lt_iff_lt_mul v.posInt, neg_mul, Nat.cast_mul]

theorem shell_iff (n : ℕ) (x : ℤ) :
    D.Shell (n+1) x ↔ D.Shell n (x/D.L) := by
  simp only [Shell, ← not_lt, v.mag_lt_div]

theorem contains (x : ℤ) : ∃ n : ℕ, mag x < D.radius (n+1) := by
  have hp : 1 < D.L := lt_of_lt_of_le (by decide) v.radix
  have ha := Nat.lt_pow_self (n := mag x) hp
  have hb : D.L^(mag x) ≤ D.radius (mag x) := le_mul_of_one_le_left (by positivity) v.start
  exact ⟨mag x, ha.trans (hb.trans_lt (v.rad_mono (Nat.lt_succ_self _)))⟩

noncomputable def stage (x : ℤ) := Nat.find (v.contains x)

noncomputable def rank (x : ℤ) := D.block (v.stage x) x

theorem upper (x : ℤ) : mag x < D.radius (v.stage x + 1) := Nat.find_spec (v.contains x)

theorem lower (x : ℤ) {n : ℕ} (h : v.stage x = n+1) : D.Shell (n+1) x := by
  have ht := Nat.find_min (v.contains x) (show n < v.stage x by omega)
  exact ⟨not_lt.mp ht, h ▸ v.upper x⟩

theorem base_eq {x : ℤ} (h : mag x < D.radius 1) : v.rank x = D.base x := by
  have hz : v.stage x = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (v.contains x) h)
  rw [rank, hz, block]

theorem of_shell {x : ℤ} {n : ℕ} (h : D.Shell n x) : v.stage x = n := by
  have hl : v.stage x ≤ n := Nat.find_min' (v.contains x) h.2
  by_contra! hh
  have hu := v.upper x
  exact not_lt.mpr h.1 (hu.trans_le (v.rad_mono.monotone (by omega)))

theorem outer {x : ℤ} (h : D.radius 1 ≤ mag x) : ∃ n, D.Shell (n+1) x := by
  have hn := v.upper x
  rcases Nat.eq_zero_or_pos (v.stage x) with hz | hp
  · rw [hz] at hn; exact False.elim (not_lt.mpr h hn)
  · exact ⟨_, v.lower x (show v.stage x = v.stage x - 1 + 1 by omega)⟩

theorem recurrence {x : ℤ} {n : ℕ} (h : D.Shell (n+1) x) :
    v.rank x = v.rank (x/D.L) + D.gap n * (D.digit n x + 1) := by
  rw [rank, v.of_shell h, block, rank, v.of_shell ((v.shell_iff _ _).mp h)]

theorem digit_lt (n : ℕ) (x : ℤ) : D.digit n x < D.L := by
  have := v.range x
  unfold digit; split <;> omega

theorem digit_eq (n : ℕ) (x y : ℤ) :
    D.digit n x = D.digit n y ↔ x%D.L = y%D.L := by
  have := v.range x
  have := v.range y
  rw [← v.congr]
  unfold digit
  split <;> omega

theorem gap_eq (n : ℕ) : D.limit n + D.gap n = D.limit (n+1) := by
  exact Nat.add_sub_of_le (v.lim_mono (Nat.lt_succ_self n)).le

theorem gap_mul (n : ℕ) : D.limit (n+1) + D.gap n * D.L = D.limit (n+2) := by
  rw [show n+2 = n+1+1 by rfl, limit_succ _ (n+1), ← v.gap_eq n, add_mul, v.gap_eq,
    ← limit_succ]

end Valid
end Data
end Erdos195.Radix
