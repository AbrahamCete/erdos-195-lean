import Erdos195.JettyPool

/-! # Aligning the first surviving mesh at bounded additional cost -/

namespace Erdos195.Jetty
open Erdos195.Span Reef Flare Tide Swell

set_option exponentiation.threshold 720

/-- A local view in the affine coordinates of a column of depth k.
All costs still refer to the unscaled coordinates. -/
structure Desk (p : Ranking) (a : Guide 40) (k : ℕ) (r O : ℤ) (n C : ℕ) : Prop where
  inj : Function.Injective p
  free : FourFree p
  live : a.cost k r ≤ C+3
  still : ∀ (i : ℕ) (x z : ℤ), O-2^(bits 64 n+700) ≤ x → 0 < z → z ≤ 2^700 →
    i ≤ bits 64 n+700 → a.cost (k+i) (2^k*x+r) ≤ C+700 → ¬Desc p x (z*2^i)

variable {a : Guide 40} {p : Ranking} {x y O r z f s t : ℤ} {k d C n i : ℕ}

theorem Desk.well (w : Desk p a k r O n C) : Rill.Well p O (2^80) 1 := by
  refine ⟨w.inj,w.free,by decide,le_rfl,?_⟩
  intro j u hj hu he _ hd
  have hh : Rill.price (2^80)*1 ≤ 2^700 := by norm_num [Rill.price]
  have hl := hh.trans (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
    (show 700 ≤ bits 64 n+700 by omega))
  have hc : a.cost (k+0) (2^k*j+r) ≤ C+700 := by
    rw [add_zero,a.translate];exact w.live.trans (by omega)
  exact w.still 0 j u (by omega) hu (he.trans hh) (Nat.zero_le _) hc (by simpa using hd)

private theorem before (hs : O ≤ s) (hf : 0 < f) (hb : f ≤ 2^73)
    (hx : -(2^600)*(2^bits 64 n) ≤ x) :
    O-2^(bits 64 n+700) ≤ s+f*x := by
  have he := mul_le_mul_of_nonneg_left hx hf.le
  have hh : f*2^600 ≤ 2^700 :=
    (mul_le_mul_of_nonneg_right hb (by positivity)).trans (by norm_num)
  have := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℤ)^bits 64 n)
  rw [pow_add,mul_comm (2^bits 64 n)]
  rw [←mul_assoc,mul_neg,neg_mul] at he
  omega

private theorem exponent (hd : d ≤ 73) (ht : 0 < t)
    (he : 2^i*t ≤ 2^600*(2^bits 64 n)) : d+i ≤ bits 64 n+700 := by
  have hh := (le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℤ)^i)
    (show 1 ≤ t by omega)).trans he
  rw [←pow_add] at hh
  have := (pow_le_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp hh
  omega

private theorem scaled (h : Desc (lane p s (2^d*z)) x (2^i*t)) :
    Desc p (s+2^d*z*x) (z*t*2^(d+i)) := by
  unfold Desc lane at *
  rw [pow_add]
  ring_nf at h ⊢
  exact h

theorem Desk.dry (w : Desk p a k r O n C) (hs : O ≤ s) (hd : d ≤ 73)
    (hk : 40 ∣ k+d) (hz : 0 < z) (hu : 2^d*z ≤ 2^73) (ho : Odd z) :
    Dry (lane p s (2^d*z)) (shift a hk (2^k*s+r) ho) (2^bits 64 n) := by
  have hf : 0 < 2^d*z := by positivity
  have hb : z ≤ 2^73 :=
    (le_mul_of_one_le_left hz.le (one_le_pow₀ (by decide : (1:ℤ) ≤ 2))).trans hu
  refine ⟨Rill.laneInj w.inj _ hf,Rill.laneFree w.free _ _,
    (show 8*Q ≤ (2:ℤ)^64 by decide).trans (pow_le_pow_right₀ (by decide)
      (by unfold bits;omega)),?_⟩
  intro i x t ht hb' he hx hh h
  have h₀ : a.cost (k+d) (2^k*s+r) ≤ C+3+d := by
    have := a.grow k d (2^k*s+r)
    rw [a.translate] at this
    exact this.trans (Nat.add_le_add_right w.live _)
  have hc : a.cost (k+(d+i)) (2^k*(s+2^d*z*x)+r) ≤ C+700 := by
    rw [←add_assoc k d i,show 2^k*(s+2^d*z*x)+r =
      2^k*s+r+2^(k+d)*z*x by rw [pow_add];ring]
    change a.cost (k+d+i) (2^k*s+r+2^(k+d)*z*x) - a.cost (k+d) (2^k*s+r) ≤
      allowance 40 at he
    have : allowance 40 ≤ 600 := by decide
    omega
  have ht' : z*t ≤ 2^700 :=
    (mul_le_mul hb hb' ht.le (by positivity)).trans (by norm_num [alphabet])
  exact w.still _ _ _ (before hs hf hu hx) (mul_pos hz ht) ht' (exponent hd ht hh)
    hc (scaled h)

end Erdos195.Jetty
