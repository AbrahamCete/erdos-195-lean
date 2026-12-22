import Erdos195.StraitError

/-! # Spend one unit of resolution on the quotient branch only -/

namespace Erdos195.Strait
open Finset

variable {P : Finset ℕ} {p n U : ℕ}

private theorem spare (hp : 0 < p) (hu : p ≤ U) (n b : ℕ) {w : ℝ} (hw : 1 ≤ w) :
    2*((2*(U:ℝ))^b+↑(n/p:ℕ))*w + (2:ℝ)^(b+1) ≤
      (2/p)*((2*(U:ℝ))^(b+1)+n)*w := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hu' : (p:ℝ) ≤ U := by exact_mod_cast hu
  have hw' : 0 ≤ w := by linarith
  have h₀ : (2:ℝ)^b ≤ (2*(U:ℝ))^b := by
    have := show (1:ℝ) ≤ U by exact_mod_cast hp.trans_le hu
    gcongr;linarith
  have h₁ := Nat.cast_div_le (α := ℝ) (m := n) (n := p)
  have h₂ : (2:ℝ)^(b+1) ≤ 2*(2*(U:ℝ))^b*w := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (2*(U:ℝ))^b)
    linarith only [h₀,this]
  have h₃ : p*((2*(U:ℝ))^b) ≤ (U:ℝ)*((2*(U:ℝ))^b) :=
    mul_le_mul_of_nonneg_right hu' (by positivity)
  have h₄ : 2*((2*(U:ℝ))^b+↑(n/p:ℕ))+2*(2*(U:ℝ))^b ≤
      (2/p)*((2*(U:ℝ))^(b+1)+n) := by
    rw [pow_succ,div_mul_eq_mul_div]
    apply (le_div_iff₀ hp').mpr
    linarith only [(le_div_iff₀ hp').mp h₁,h₃]
  linarith only [h₂,mul_le_mul_of_nonneg_right h₄ hw']

theorem Table.interpolate (h : Table P U) (n b : ℕ) :
    (2:ℝ)^b*|err P n| ≤ ((2*(U:ℝ))^b+n)*load P^2 := by
  induction P using Finset.induction_on generalizing n b with
  | empty => simp [err,sift,rate,load,show clean ∅ = fun _ => True by ext;simp [clean]]
             positivity
  | @insert p P hn ih =>
    have l := one_le_pow₀ (one_load (insert p P)) (n := 2)
    cases b with
    | zero =>
      rw [pow_zero,pow_zero,one_mul]
      exact ((h.trivial n).trans (by linarith : (n:ℝ) ≤ 1+n)).trans
        (le_mul_of_one_le_right (by positivity) l)
    | succ b =>
      have q := h p (mem_insert_self ..)
      have k := spare q.1.pos q.2 n b (one_le_pow₀ (one_load P) (n := 2))
      have h₀ := mul_le_mul_of_nonneg_left (h.split hn n) (by positivity : 0 ≤ (2:ℝ)^(b+1))
      have s := ih h.down n (b+1)
      have t := ih h.down (n/p) b
      have g : 0 ≤ ((2*(U:ℝ))^(b+1)+n)*((p:ℝ)⁻¹)^2*load P^2 := by positivity
      rw [load_add hn]
      rw [pow_succ 2] at h₀ s ⊢
      rw [pow_succ 2,div_eq_mul_inv] at k
      linarith only [h₀,s,t,k,g]

end Erdos195.Strait
