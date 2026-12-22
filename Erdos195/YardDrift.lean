import Erdos195.YardRadius

/-! # A ternary propagation principle with arbitrarily sparse extra digits -/

namespace Erdos195.Yard
open Erdos195.Helm Erdos195.Spar Erdos195.RayMerge

/-- No density or upper-gap assumption on the additional digits.
The threshold for using such a digit grows only linearly in its value. -/
structure Drift (M : ℕ) (P : ℕ → Prop) : Prop where
  small : ∀ {t e : ℕ}, M ≤ t → e < 3 → P t → P (3*t+e)
  jump : ∀ N : ℕ, ∃ e : ℕ, N ≤ e ∧
    ∀ {t : ℕ}, M*(e+1) ≤ t → P t → P (3*t+e)

variable {M t d e n Q : ℕ} {P : ℕ → Prop}

theorem Drift.pad (f : Drift M P) (h : M ≤ t) (v : P t) (k : ℕ) :
    ∀ d : ℕ, d < 3^k → P (t*3^k+d) := by
  induction k with
  | zero =>
    intro d dh
    simp only [pow_zero] at dh
    simpa [show d = 0 by omega] using v
  | succ k ih =>
    intro d dh
    rw [pow_succ] at dh
    have q := ih (d/3) (by omega)
    have b : M ≤ t*3^k+d/3 :=
      (h.trans (Nat.le_mul_of_pos_right t (show 0<3^k by positivity))).trans (by omega)
    have w := f.small b (Nat.mod_lt d (by decide : 0<3)) q
    rw [pow_succ,←mul_assoc]
    rwa [show t*3^k*3+d=3*(t*3^k+d/3)+d%3 by rw [mul_add,mul_comm 3];omega]

theorem Drift.advance (f : Drift M P) (h : M*3^n ≤ t) (v : P t) (q : 3 ≤ Q) :
    ∃ k e : ℕ, Q*e < 3^n*3^(k+1) ∧ 3^n*3^(k+1) ≤ 3*Q*e ∧
      P (t*3^(k+1)+e) := by
  obtain ⟨e,price,a⟩ := f.jump (3^n)
  have b : 3^0*3^n ≤ Q*e := by
    rw [pow_zero,one_mul]
    exact price.trans (Nat.le_mul_of_pos_left e (by omega))
  obtain ⟨k,_,lo,hi⟩ := rung_at (show 1<3 by decide) (by positivity) b
  rw [mul_comm _ (3^n)] at lo hi
  refine ⟨k,e,hi,?_,?_⟩
  · rw [pow_succ,←mul_assoc,mul_assoc 3,mul_comm _ 3]
    exact Nat.mul_le_mul_left _ lo
  have big : e+1 ≤ 3^n*3^k := by
    rw [pow_succ,←mul_assoc] at hi
    have := Nat.mul_le_mul_right e q
    omega
  have cost : M*(e+1) ≤ t*3^k := by
    calc
      _ ≤ M*(3^n*3^k) := by gcongr
      _ = M*3^n*3^k := by rw [mul_assoc]
      _ ≤ _ := by gcongr
  have old := f.pad ((Nat.le_mul_of_pos_right M (show 0<3^n by positivity)).trans h)
    v k 0 (by positivity)
  rw [add_zero] at old
  rw [pow_succ,←mul_assoc,mul_comm _ 3]
  exact a cost old

end Erdos195.Yard
