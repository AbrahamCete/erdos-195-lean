import Erdos195.Blocks
import Mathlib.Order.PiLex

/-!
# Binary orders on signed integers

A preference can choose a bit separately at every low residue. Euclidean
division by powers of two is used throughout, also at negative inputs.
-/

namespace Erdos195

abbrev Preference := ℕ → ℤ → ℤ

/-- The order key favours equality with the selected bit. -/
def key (e : Preference) (x : ℤ) (k : ℕ) : Bool :=
  decide (x / 2^k % 2 ≠ e k (x % 2^k) % 2)

def code (e : Preference) (x : ℤ) : Lex (ℕ → Bool) := toLex (key e x)

/-- Preference in local coordinates; a noncanonical representative
`r` can shift the names of the two bits. -/
def bit (e : Preference) (k : ℕ) (r : ℤ) : ℤ :=
  (e k (r % 2^k) - r / 2^k) % 2

theorem bit_cases (e : Preference) (k : ℕ) (r : ℤ) :
    bit e k r = 0 ∨ bit e k r = 1 := Int.emod_two_eq_zero_or_one _

theorem bit_canonical (e : Preference) (k : ℕ) {r : ℤ}
    (hr : 0 ≤ r) (hr' : r < 2^k) : bit e k r = e k r % 2 := by
  simp [bit, Int.ediv_eq_zero_of_lt hr hr', Int.emod_eq_of_lt hr hr']

theorem key_at (e : Preference) (k : ℕ) (r a : ℤ) :
    key e (2^k*a+r) k = decide (a%2 ≠ bit e k r) := by
  unfold key bit
  rw [add_comm _ r, Int.add_mul_ediv_left _ _ (by positivity), Int.add_mul_emod_self_left]
  simp only [decide_eq_decide]
  omega

theorem key_below (e : Preference) {j k : ℕ} (hj : j < k) (r a : ℤ) :
    key e (2^k*a+r) j = key e r j := by
  obtain ⟨m, hm⟩ := pow_dvd_pow (2 : ℤ) (Nat.succ_le_of_lt hj)
  have he : (2:ℤ)^k*a+r = 2^j*(2*m*a) + r := by
    rw [hm, pow_succ]
    ring
  rw [he, key_at, show key e r j = decide ((0:ℤ)%2 ≠ bit e j r) by
    simpa using key_at e j r 0]
  rw [mul_assoc, show (2*(m*a))%2 = (0:ℤ)%2 by omega]

theorem code_split (e : Preference) (k : ℕ) (r : ℤ) {a b : ℤ}
    (hd : a%2 ≠ b%2) :
    code e (2^k*a+r) < code e (2^k*b+r) ↔ a%2 = bit e k r := by
  have hdir (x y : ℤ) (hne : x%2 ≠ y%2) (hx : x%2 = bit e k r) :
      code e (2^k*x+r) < code e (2^k*y+r) := by
    change ∃ i, (∀ j, j < i → key e (2^k*x+r) j = key e (2^k*y+r) j) ∧
      key e (2^k*x+r) i < key e (2^k*y+r) i
    refine ⟨k, fun j hj => (key_below e hj r x).trans (key_below e hj r y).symm, ?_⟩
    rw [key_at, key_at]
    simp [← hx, hne.symm]
  constructor
  · intro h
    by_contra hn
    have := bit_cases e k r
    exact lt_asymm h (hdir b a hd.symm (by omega))
  · exact hdir _ _ hd

/-- Least differing bit, with a canonical nonnegative common residue. -/
theorem first_split (x y : ℤ) (hne : x ≠ y) :
    ∃ (k : ℕ) (r a b : ℤ), 0 ≤ r ∧ r < 2^k ∧ a%2 ≠ b%2 ∧
      x = 2^k*a+r ∧ y = 2^k*b+r := by
  by_cases he : x%2 = y%2
  · obtain ⟨k,r,a,b,hr,hr',hd,hx,hy⟩ := first_split (x/2) (y/2) (by omega)
    refine ⟨k+1, 2*r+x%2, a, b, by omega, ?_, hd, ?_, ?_⟩
    · rw [pow_succ]
      omega
    · rw [pow_succ, show (2:ℤ)^k*2*a = 2*(2^k*a) by ring]
      omega
    · rw [pow_succ, show (2:ℤ)^k*2*b = 2*(2^k*b) by ring]
      omega
  · exact ⟨0, 0, x, y, by simp [he]⟩
termination_by (x-y).natAbs
decreasing_by omega

theorem code_injective (e : Preference) : Function.Injective (code e) := by
  intro x y he
  by_contra hn
  obtain ⟨k,r,a,b,_,_,hd,rfl,rfl⟩ := first_split x y hn
  have := bit_cases e k r
  by_cases ha : a%2 = bit e k r
  · exact ne_of_lt ((code_split e k r hd).mpr ha) he
  · exact ne_of_lt ((code_split e k r hd.symm).mpr (by omega)) he.symm

theorem binary_no_three {e : Preference} {x y : ℤ}
    (hxy : code e x < code e y) (hyz : code e y < code e (2*y-x)) : False := by
  obtain ⟨k,r,a,b,_,_,hd,rfl,rfl⟩ := first_split x y (fun he => (ne_of_lt hxy)
    (congrArg (code e) he))
  rw [show (2:ℤ)*(2^k*b+r)-(2^k*a+r) = 2^k*(2*b-a)+r by ring] at hyz
  have ha := (code_split e k r hd).mp hxy
  have hb := (code_split e k r (a := b) (b := 2*b-a) (by omega)).mp hyz
  exact hd (ha.trans hb.symm)

/-- Sorting a segment by one binary code satisfies the no-ABA condition
at every node, including all its signed translates. -/
theorem binary_blocks {p : Ranking} {l n : ℕ} {f : ℕ → ℕ} (hf : Monotone f)
    (e : ℕ → Preference)
    (hs : ∀ x y, l ≤ p x → p x < p y → p y < n → f (p x) = f (p y) →
      code (e (f (p x))) x < code (e (f (p x))) y) :
    Blocks p l n f := by
  refine ⟨hf, ?_⟩
  intro k r a b c ha hab hbc hc hd hd'
  unfold zoom at *
  have hf₁ := hf hab.le
  have hf₂ := hf hbc.le
  by_contra hn
  have he₁ := le_antisymm hf₁ (by omega)
  have he₂ := le_antisymm hf₂ (by omega)
  have h₁ := (code_split _ k r hd).mp (hs _ _ ha hab (hbc.trans hc) he₁)
  have h₂ := (code_split _ k r hd'.symm).mp (hs _ _ (ha.trans hab.le) hbc hc he₂)
  rw [he₁] at h₁
  exact hd (h₁.trans h₂.symm)

end Erdos195
