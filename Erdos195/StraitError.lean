import Erdos195.StraitMean

/-! # Interpolated remainder for the elementary prime sieve -/

namespace Erdos195.Strait
open Finset

noncomputable def err (P : Finset ℕ) (n : ℕ) : ℝ :=
  #(sift P n) - (n:ℝ)*rate P

variable {P : Finset ℕ} {p n U : ℕ}

theorem one_load (P : Finset ℕ) : 1 ≤ load P := by
  induction P using Finset.induction_on with
  | empty => simp [load]
  | @insert p P h ih =>
    rw [load_add h]
    exact one_le_mul_of_one_le_of_one_le (by linarith [show 0 ≤ (p:ℝ)⁻¹ by positivity]) ih

theorem Table.trivial (h : Table P U) (n : ℕ) : |err P n| ≤ n := by
  have hn : #(sift P n) ≤ n := by simpa [sift] using card_filter_le (Icc 1 n) (clean P)
  have hl := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h.rate_bounds.1
  have hh := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) h.rate_bounds.2
  unfold err
  exact abs_sub_le_iff.mpr ⟨by linarith [show (↑(#(sift P n)):ℝ) ≤ n by exact_mod_cast hn],
    by linarith [Nat.cast_nonneg (α := ℝ) #(sift P n)]⟩

theorem Table.split (h : Table (insert p P) U) (hn : p ∉ P) (n : ℕ) :
    |err (insert p P) n| ≤ |err P n| + |err P (n/p)| + 1 := by
  have hp := (h p (mem_insert_self ..)).1
  have ev : (↑(#(sift (insert p P) n)):ℝ) + #(sift P (n/p)) = #(sift P n) := by
    exact_mod_cast cross h.down hp hn n
  have h₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have g : (n:ℝ)/p < ↑(n/p:ℕ)+1 := by
    rw [div_lt_iff₀ h₀,mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ n hp.pos
  have ge : (↑(n/p:ℕ):ℝ) ≤ (n:ℝ)/p := Nat.cast_div_le
  have e : err (insert p P) n = err P n - err P (n/p) +
      ((n:ℝ)/p-↑(n/p:ℕ))*rate P := by
    unfold err
    rw [rate,prod_insert hn,div_eq_mul_inv]
    unfold rate at *
    linarith only [ev]
  rw [e]
  apply le_trans (abs_add_le ..)
  apply add_le_add (by simpa using abs_sub_le (err P n) 0 (err P (n/p)))
  rw [abs_of_nonneg (mul_nonneg (by linarith only [ge] : 0 ≤ (n:ℝ)/p-↑(n/p:ℕ))
    h.down.rate_bounds.1)]
  exact (mul_le_of_le_one_left h.down.rate_bounds.1 (by linarith only [g])).trans h.down.rate_bounds.2

end Erdos195.Strait
