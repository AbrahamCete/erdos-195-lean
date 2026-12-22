import Erdos195.RippleBalance

/-!
# An unconditional spectral obstruction on an ordinary interval

The input forbids monotone fours only at actual, non-wrapping
progressions. The conclusion detects a nonzero cyclic frequency.
-/

namespace Erdos195.Ripple
open Finset AddChar
open scoped BigOperators
noncomputable section

variable {N : ℕ} [NeZero N] {α : Type*} [LinearOrder α]

/-- Avoidance in the open interval (0,N); zero can carry any label. -/
def Safe (L : ZMod N → α) : Prop :=
  ∀ x d : ℕ, 0 < x → 0 < d → x+3*d < N →
    Free (L x) (L ((x+d:ℕ) : ZMod N)) (L ((x+2*d:ℕ) : ZMod N))
      (L ((x+3*d:ℕ) : ZMod N))

omit [NeZero N] in
theorem window {L : ZMod N → α} (h : Safe L) {K : ℕ} (room : 32*K ≤ N)
    (q : Draw K) (i : ℕ) (hi : i ≤ 1) :
    Free (L (z N i q)) (L (z N (i+1) q)) (L (z N (i+2) q)) (L (z N (i+3) q)) := by
  have E (j : ℕ) : site (i+j) q = site i q + j*step q := by unfold site; ring
  have t := site_lt room (i+3) (by omega) q
  rw [E 3] at t
  unfold z
  rw [E 1,one_mul,E 2,E 3]
  exact h _ _ (site_pos i q) (step_pos q) t

theorem bal_zero (L : ZMod N → α) (a : α) : fourier (bal L a) 0 = 0 := by
  simp only [fourier_zero,bal,expect_sub_distrib,Fintype.expect_const,sub_self,Complex.ofReal_zero]

theorem fourier_const (r : ZMod N) (hr : r ≠ 0) (c : ℝ) :
    fourier (fun _ => c) r = 0 := by
  simp only [fourier,coeff,id,← mul_expect,Fintype.expect_eq_sum_div_card,
    mul_comm _ r,orthogonal,hr,ite_false,zero_div,mul_zero]

theorem bal_ne (L : ZMod N → α) (a : α) (r : ZMod N) (hr : r ≠ 0) :
    fourier (bal L a) r = fourier (fun x => pin a (L x)) r := by
  have h := fourier_const r hr (𝔼 y, pin a (L y))
  simp only [fourier,coeff,bal,Complex.ofReal_sub,sub_mul,expect_sub_distrib] at *
  rw [h,sub_zero]

/-- Bias is absolute, independent of both interval length and labeling. -/
theorem bias [Fintype α] {L : ZMod N → α} (large : 32 ≤ N) (few : Fintype.card α ≤ 8192)
    (small : collision L ≤ 1/4096) (h : Safe L) :
    ∃ a : α, ∃ r : ZMod N, r ≠ 0 ∧ threshold < ‖fourier (fun x => pin a (L x)) r‖ := by
  by_contra! no
  have f : Flat L := by
    intro a r
    by_cases hr : r = 0
    · rw [hr,bal_zero,norm_zero]
      unfold threshold
      norm_num
    rw [bal_ne _ _ _ hr]
    exact no a r hr
  let K := N/32
  have : NeZero K := ⟨by unfold K; omega⟩
  have room : 32*K ≤ N := by unfold K; omega
  have wide : N ≤ 64*K := by unfold K; omega
  exact obstruction small (fun q => window h room q 0 (by decide))
    (fun q => window h room q 1 (by decide)) (f.mixed few room wide)

end
end Erdos195.Ripple
