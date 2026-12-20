import Erdos195.RunGrowth
import Mathlib.Tactic.Linarith

/-! # Explicit sublinear estimates, with a uniform linear-plus-constant form -/

open Finset

namespace Erdos195.Runs

/-- The exponential base 2 in the width-3 recurrence is independent of
the allowed number of alternations. -/
theorem toll_poly (j k : ℕ) :
    toll j k ≤ 4*2^j*(3*j+1)^k := by
  induction j generalizing k with
  | zero => simp [toll]
  | succ j ih =>
    cases k with
    | zero =>
      simp only [toll,pow_zero,mul_one]
      have : 0 < (2:ℕ)^(j+1) := by positivity
      omega
    | succ k =>
      have h := ih (k+1)
      have h' := ih k
      have hh := Nat.pow_le_pow_left (show 3*j+1 ≤ 3*(j+1)+1 by omega) k
      have hh' := Nat.mul_le_mul_left (2^j*(3*(j+1)+1)) hh
      have pos : 1 ≤ 2^j*(3*j+1)^k := Nat.succ_le_of_lt (by positivity)
      rw [toll,pow_succ,pow_succ]
      rw [pow_succ] at h
      nlinarith

theorem toll_simple (j k : ℕ) :
    2^j * toll j k ≤ 20^k * 5^j := by
  induction j generalizing k with
  | zero =>
    simp only [toll,pow_zero,mul_one]
    exact Nat.succ_le_of_lt (by positivity)
  | succ j ih =>
    cases k with
    | zero =>
      simp only [toll,pow_zero,mul_one,one_mul]
      exact Nat.pow_le_pow_left (by decide) _
    | succ k =>
      have h := ih (k+1)
      have h' := ih k
      have h2 := Nat.pow_le_pow_left (show 2 ≤ 5 by decide) j
      have h3 := Nat.le_mul_of_pos_left (5^j) (show 0 < 20^k by positivity)
      rw [pow_succ] at h
      rw [toll,pow_succ,pow_succ,pow_succ]
      nlinarith

private theorem boost (j : ℕ) : (j+5)*5^j ≤ 5*6^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have := Nat.mul_le_mul_right 6 ih
    rw [pow_succ,pow_succ]
    nlinarith [Nat.zero_le (j*5^j)]

theorem rate (k D : ℕ) : ∃ j : ℕ, D*toll j k ≤ 3^j := by
  let j := 5*(D*20^k)
  refine ⟨j,?_⟩
  have h : D*20^k*5^j ≤ 6^j := by
    have := boost j
    have hj := Nat.mul_le_mul_right (5^j) (show 5*(D*20^k) ≤ j+5 by unfold j; omega)
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^j by positivity)
  have := Nat.mul_le_mul_left D (toll_simple j k)
  rw [← mul_pow, show 2*3 = 6 by decide]
  nlinarith

/-- A useful uniform form, including short intervals. -/
theorem interval_rate (k D : ℕ) : ∃ B : ℕ, ∀ {p : Ranking} {a b : ℤ}
    {s : Bool} {M : Finset ℤ}, Function.Injective p → FourFree p →
    Marked p a b s k M → D*#M ≤ (b-a).toNat + B := by
  obtain ⟨j,hj⟩ := rate k D
  let R : ℕ := 3^j
  refine ⟨R,?_⟩
  intro p a b s M hp h4 hm
  have hR : 0 < (R:ℤ) := by unfold R; positivity
  have work (y : ℤ) (hy : a ≤ y) :
      ∀ m : ℕ, b-y ≤ (m:ℤ)*R → D * #(part M y b) ≤ m*R := by
    intro m
    induction m generalizing y with
    | zero =>
      intro h
      have : (b-y).toNat = 0 := by omega
      have hh := width M y b
      rw [this] at hh
      simp [Nat.eq_zero_of_le_zero hh]
    | succ m ih =>
      intro h
      by_cases hs : b ≤ y+R
      · have hb := growth hp h4 j k (show b-y ≤ (R:ℤ) by omega) (hm.sub hy le_rfl)
        exact (Nat.mul_le_mul_left D hb).trans
          (hj.trans (Nat.le_mul_of_pos_left R (by omega)))
      · have hb := growth hp h4 j k (show y+(R:ℤ)-y ≤ (R:ℤ) by omega)
          (hm.sub hy (show y+(R:ℤ) ≤ b by omega))
        have hh : D * #(part M y (y+R)) ≤ R := (Nat.mul_le_mul_left D hb).trans hj
        have h' := ih (y+R) (by omega) (by push_cast at h; rw [add_one_mul] at h; omega)
        rw [split_card M y (y+R) b (by omega) (by omega),mul_add,Nat.succ_mul]
        omega
  let N := (b-a).toNat
  have hlo := Nat.div_mul_le_self N R
  have hhi : N < (N/R+1)*R := by
    have := Nat.mod_add_div N R
    have := Nat.mod_lt N (show 0 < R by omega)
    rw [Nat.add_one_mul,mul_comm (N/R) R]
    omega
  have hh := work a le_rfl (N/R+1) (by rw [← Nat.cast_mul]; unfold N at *; omega)
  rw [part_all hm,Nat.add_one_mul] at hh
  exact hh.trans (Nat.add_le_add_right hlo R)

end Erdos195.Runs
