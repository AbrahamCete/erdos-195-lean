import Erdos195.RippleSpectrum

/-!
# Small Fourier coefficients imply a small short-rectangle test

For two arbitrary injections p and q, the matrix f(p(x)+q(y)) has
small discrepancy against bounded product tests when all coefficients
of f are small. Each side needs only a 1/64 fraction of the modulus.
-/

namespace Erdos195.Ripple
open Finset AddChar ZMod
open scoped BigOperators
noncomputable section

variable {N : ℕ} [NeZero N] {Ω : Type*} [Fintype Ω]

theorem box_expansion (p q : Ω → ZMod N) (f : ZMod N → ℝ) (g h : Ω → ℝ) :
    ((𝔼 x, 𝔼 y, f (p x + q y)*g x*h y : ℝ) : ℂ) =
    ∑ r, fourier f r * coeff (fun i => -p i) g r * coeff (fun i => -q i) h r := by
  simp only [Complex.ofReal_expect,Complex.ofReal_mul,inversion f,sum_mul,expect_sum_comm]
  apply sum_congr rfl
  intro r _
  unfold coeff
  rw [mul_expect _ _ (fourier f r),expect_mul]
  apply expect_congr rfl
  intro x _
  rw [mul_expect]
  apply expect_congr rfl
  intro y _
  rw [add_mul,neg_add, map_add_eq_mul, neg_mul, neg_mul]
  ring

variable [Nonempty Ω]

theorem sampled_bound (p : Ω → ZMod N) (hp : Function.Injective p)
    (wide : N ≤ 64*Fintype.card Ω) (g : Ω → ℝ) (hg : ∀ i, |g i| ≤ 20) :
    ∑ r, ‖coeff p g r‖^2 ≤ 25600 := by
  rw [parseval p hp]
  have B : 𝔼 i, (g i)^2 ≤ (400:ℝ) := by
    refine expect_le univ_nonempty fun i _ => ?_
    have h := abs_le.mp (hg i)
    nlinarith
  have C : (N:ℝ) ≤ 64*(Fintype.card Ω:ℝ) := by exact_mod_cast wide
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := Ω))).mpr
  linarith only [C,mul_le_mul_of_nonneg_right B (Nat.cast_nonneg (α := ℝ) N)]

theorem box_bound (p q : Ω → ZMod N) (hp : Function.Injective p)
    (hq : Function.Injective q) (wide : N ≤ 64*Fintype.card Ω)
    (f : ZMod N → ℝ) {δ : ℝ} (pos : 0 ≤ δ) (hf : ∀ r, ‖fourier f r‖ ≤ δ)
    (g h : Ω → ℝ) (hg : ∀ x, |g x| ≤ 20) (hh : ∀ y, |h y| ≤ 20) :
    |𝔼 x, 𝔼 y, f (p x + q y)*g x*h y| ≤ δ * 25600 := by
  let G := coeff (fun i => -p i) g
  let T := coeff (fun i => -q i) h
  have BG : ∑ r, ‖G r‖^2 ≤ 25600 :=
    sampled_bound _ (fun _ _ h => hp (neg_injective h)) wide g hg
  have BT : ∑ r, ‖T r‖^2 ≤ 25600 :=
    sampled_bound _ (fun _ _ h => hq (neg_injective h)) wide h hh
  rw [← Real.norm_eq_abs, ← Complex.norm_real,box_expansion]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r, δ * ((‖G r‖^2+‖T r‖^2)/2) := by
      refine sum_le_sum fun r _ => ?_
      change ‖fourier f r * G r * T r‖ ≤ _
      rw [norm_mul,norm_mul,mul_assoc]
      exact mul_le_mul (hf r) (by nlinarith only [sq_nonneg (‖G r‖-‖T r‖)])
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) pos
    _ ≤ _ := by
      rw [← mul_sum,← sum_div,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (by linarith only [BG,BT]) pos

end
end Erdos195.Ripple
