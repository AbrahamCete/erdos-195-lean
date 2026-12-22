import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite cyclic transform with arbitrary sampling maps

A restriction estimate for an injection suffices: the short variables
in the progression sampler need not run over the whole cyclic group.
No primality or coprimality hypotheses on the modulus are involved.
-/

namespace Erdos195.Ripple
open Finset AddChar ZMod
open scoped BigOperators ComplexConjugate
noncomputable section

variable {N : ℕ} [NeZero N] {Ω : Type*} [Fintype Ω]

def coeff (p : Ω → ZMod N) (f : Ω → ℝ) (r : ZMod N) : ℂ :=
  𝔼 x, (f x : ℂ) * stdAddChar (p x * r)

def fourier (f : ZMod N → ℝ) := coeff id f

theorem orthogonal (t : ZMod N) :
    ∑ r, stdAddChar (t*r) = if t = 0 then (N:ℂ) else 0 := by
  by_cases h : t = 0
  · simp [h,map_zero_eq_one,ZMod.card]
  · simp only [h,ite_false]
    exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)

theorem inversion (f : ZMod N → ℝ) (x : ZMod N) :
    (f x : ℂ) = ∑ r, fourier f r * stdAddChar (-(x*r)) := by
  simp only [fourier,coeff,id,expect_mul,mul_assoc,← map_add_eq_mul,
    ← sub_eq_add_neg, ← sub_mul]
  rw [← expect_sum_comm]
  simp only [← mul_sum,orthogonal,sub_eq_zero,mul_ite,mul_zero,
    Fintype.expect_eq_sum_div_card,ZMod.card,sum_ite_eq',mem_univ,ite_true]
  exact (mul_div_cancel_right₀ _ (NeZero.ne (N:ℂ))).symm

theorem coeff_sq (p : Ω → ZMod N) (f : Ω → ℝ) (r : ZMod N) :
    ((‖coeff p f r‖^2 : ℝ) : ℂ) =
    𝔼 x, 𝔼 y, ((f x : ℂ) * f y) * stdAddChar ((p y-p x)*r) := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  unfold coeff
  rw [map_expect,expect_mul]
  apply expect_congr rfl
  intro x _
  rw [mul_expect]
  apply expect_congr rfl
  intro y _
  rw [map_mul,Complex.conj_ofReal,← map_neg_eq_conj,sub_mul,sub_eq_add_neg,
    map_add_eq_mul]
  ring

theorem parseval (p : Ω → ZMod N) (hp : Function.Injective p) (f : Ω → ℝ) :
    (∑ r, ‖coeff p f r‖^2) = (𝔼 x, (f x)^2) * N / Fintype.card Ω := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,coeff_sq,← expect_sum_comm,← mul_sum,orthogonal,sub_eq_zero,
    hp.eq_iff,mul_ite,mul_zero]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_expect,expect_div,expect_mul,sq]
  apply expect_congr rfl
  intro x _
  rw [Fintype.expect_eq_sum_div_card]
  simp

theorem parseval_full (f : ZMod N → ℝ) : ∑ r, ‖fourier f r‖^2 = 𝔼 x, (f x)^2 := by
  rw [fourier,parseval _ Function.injective_id,ZMod.card,mul_div_cancel_right₀ _ (NeZero.ne _)]

theorem fourier_zero (f : ZMod N → ℝ) : fourier f 0 = (𝔼 x, f x : ℝ) := by
  simp only [fourier,coeff,mul_zero,map_zero_eq_one,mul_one,Complex.ofReal_expect]

end
end Erdos195.Ripple
