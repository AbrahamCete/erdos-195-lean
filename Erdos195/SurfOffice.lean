import Erdos195.SurfLink
import Erdos195.SwellGate

/-! # Local service from a single stopped set -/

namespace Erdos195.Surf
open Erdos195.Span Shoal Flare Swell

structure Bureau (b h : ℕ) (E : ℝ) : Prop where
  price : 1 < E
  works : ∀ {p Z n}, Function.Injective p → FourFree p → b ≤ n →
    Veil p Z 0 n h → E*Z.size ≤ 1 → Purse p (2^n)

variable {J h n i : ℕ} {p : Ranking} {Z : Stop}
    {a q : ℤ}

private theorem extend (hd : Dy q) (hb : q ≤ 4*Q) (hi : J*i ≤ n)
    (ha : -2^24*2^n ≤ a) (w : Veil p Z 0 n (h+80)) :
    Veil (lane p a q) (Z.pull a q) (-100) (J*i) h := by
  have hp := hd.pos
  have he : (2:ℤ)^(J*i+h) ≤ 2^(n+h) := pow_le_pow_right₀ (by decide) (by omega)
  apply w.pull hp (by omega)
  · rw [pow_add,mul_comm (2^h)]
    exact mul_le_mul_of_nonneg_right (hb.trans (by decide)) (by positivity)
  have ht : (2:ℤ)^n ≤ 2^(n+h) := pow_le_pow_right₀ (by decide) (by omega)
  have := one_le_pow₀ (n := n) (by decide : (1:ℤ) ≤ 2)
  have hh := mul_le_mul hb (show 100+2^(J*i+h) ≤ 101*(2:ℤ)^(n+h) by omega)
    (by positivity) (by decide : 0 ≤ 4*Q)
  rw [←add_assoc,pow_add _ (n+h),mul_sub,mul_neg]
  norm_num [Q] at hh ⊢
  linarith

set_option exponentiation.threshold 300 in
theorem bureau : ∃ b h E, Bureau b h E := by
  obtain ⟨b,h,C,v⟩ := plan
  obtain ⟨B,E,w⟩ := v.way (H := 2^263) (by decide)
  let W := (fan:ℤ)*8^B
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (Rill.price W) (by decide : (1:ℤ)<2)
  let k := j+100
  have hh : Rill.price W ≤ 2^(h+k) :=
    hj.le.trans (pow_le_pow_right₀ (by decide) (by unfold k;omega))
  have he := w.positive
  have he' : 0 ≤ E := by linarith
  refine ⟨3*B+43,h+k+80,E*fan*(4*Q),?_,?_⟩
  · norm_num [fan,Q];linarith
  intro p Z n hp h4 hn hZ hs
  refine ⟨hp,h4,le_trans (show 8*Q ≤ (2:ℤ)^43 by decide)
    (pow_le_pow_right₀ (by decide) (by omega)),?_⟩
  intro a q ha hd hb
  have ht : E*fan*(Z.pull a q).size ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Z.pull_size a hd.pos)
      (by positivity)) ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (q:ℝ) ≤ 4*Q by exact_mod_cast hb) (by positivity))
      Z.size_nonneg).trans hs
  have g := (w.link (le_refl W) hh (by unfold k;omega)
    (Rill.laneInj hp a hd.pos) (Rill.laneFree h4 a q)
    (extend hd hb (Nat.mul_div_le n 3) ha hZ) ht (by omega)).short
  have gg : 16*start*2^n ≤ (↑(2^263*8^(n/3):ℕ):ℤ) := by
    rw [show 16*start=(2:ℤ)^260 by decide,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_ofNat]
    rw [show (8:ℤ) = 2^3 by decide, ←pow_mul,←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  rw [zero_sub] at g
  exact ⟨g.toRun,fun hx hy hz => g.arrive hx hy (hz.trans gg),
    fun hx hy hz => g.leave hx hy (hz.trans gg)⟩

end Erdos195.Surf
