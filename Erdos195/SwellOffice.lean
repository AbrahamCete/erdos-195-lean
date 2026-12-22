import Erdos195.SwellFund

/-! # Local service at any sufficiently large dyadic width

The local comparison length is a fixed multiple of the requested
width, regardless of the separate row size in the logarithmic schedule.
-/

namespace Erdos195.Swell
open Erdos195.Span Shoal Flare Finset

structure Office (Γ : ℕ → ℕ) (b h : ℕ) (E : ℝ) : Prop where
  price : 1 < E
  weight : Monotone Γ
  first : 1 ≤ Γ 0
  works : ∀ {p B n}, Function.Injective p → FourFree p → b ≤ n →
    Filed p B 0 n h → Small Γ B E → Purse p (2^n)

variable {Γ u F : ℕ → ℕ} {J Y R b h n i : ℕ} {p : Ranking} {B : Tags}
    {a q : ℤ}

private theorem extend (hd : Dy q) (hb : q ≤ 4*Q) (hi : J*i ≤ n)
    (ha : -2^24*2^n ≤ a) (w : Filed p B 0 n (h+80)) :
    Filed (lane p a q) (pull B a q) (-100) (J*i) h := by
  have hp := hd.pos
  have he : (2:ℤ)^(J*i+h) ≤ 2^(n+h) := pow_le_pow_right₀ (by decide) (by omega)
  apply w.project hp (by omega)
  · rw [pow_add,mul_comm (2^h)]
    exact mul_le_mul_of_nonneg_right (hb.trans (by decide)) (by positivity)
  have ht : (2:ℤ)^n ≤ 2^(n+h) := pow_le_pow_right₀ (by decide) (by omega)
  have := one_le_pow₀ (n := n) (by decide : (1:ℤ) ≤ 2)
  have hh := mul_le_mul hb (show 100+2^(J*i+h) ≤ 101*(2:ℤ)^(n+h) by omega)
    (by positivity) (by decide : 0 ≤ 4*Q)
  rw [←add_assoc,pow_add _ (n+h),mul_sub,mul_neg]
  norm_num [Q] at hh ⊢
  linarith

private def stretch (Y : ℕ) := 16*2^256*Y

private theorem stretched (hw : Y=2^J) (hi : n ≤ J*(i+1)) (hf : 1 ≤ F i) :
    16*start*2^n ≤ (↑(stretch Y*F i*Y^i):ℤ) := by
  have hh : (2:ℤ)^n ≤ Y*(Y:ℤ)^i := by
    refine le_trans (pow_le_pow_right₀ (by decide) hi) ?_
    rw [pow_mul,pow_succ',show (2:ℤ)^J=Y by exact_mod_cast hw.symm]
  have hv : 1 ≤ (F i:ℤ) := by omega
  unfold stretch
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left hh (by unfold start;positivity)) ?_
  unfold start
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hv) (by positivity)

private theorem local_access (v : Mint J Y R b h u F Γ)
    (hp : Function.Injective p) (h4 : FourFree p)
    (w : Filed p B 0 n (h+80))
    (hs : Small Γ B (Shoal.factor Y (stretch Y) h * (4*Q)))
    (ha : -2^24*2^n ≤ a) (hd : Dy q) (hb : q ≤ 4*Q)
    (hi : b ≤ i) (hl : J*i ≤ n) (hu : n ≤ J*(i+1))
    (hh : 64*(stretch Y:ℝ)*toll Y R u F i ≤ 1) :
    Access (lane p a q) (-100) 0 (16*start*2^n) := by
  have he := factor_large Y (stretch Y) h
  have hc : Small Γ (pull B a q) (Shoal.factor Y (stretch Y) h) := by
    apply lighter hs hd.pos (by linarith)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by linarith)
  have hc' := v.road.carry hc hi
    (v.ready _ (fun j hj => (mem_Ico.mp hj).1)) hh
  have hw : Basin (lane p a q) (pull B a q) (0-100) v.Z (J*i) h :=
    ⟨Rill.laneInj hp a hd.pos,Rill.laneFree h4 a q,v.large,v.main,by rw [zero_sub];exact extend hd hb hl ha w⟩
  have g := (hw.ticket v.toKit v.road.trim hc' (v.road.clear he hc)).short
  rw [zero_sub] at g
  have gg := stretched v.width hu (v.road.pos i)
  exact ⟨g.toRun,fun hx hy hz => g.arrive hx hy (hz.trans gg),
    fun hx hy hz => g.leave hx hy (hz.trans gg)⟩

theorem office (v : Mint J Y R b h u F Γ) :
    ∃ b' E, Office Γ b' (h+80) E := by
  obtain ⟨k,hk⟩ := v.road.enough (64*stretch Y)
  refine ⟨J*(k+b)+43,Shoal.factor Y (stretch Y) h * (4*Q),?_,v.road.weight,v.road.weighs _,?_⟩
  · have := factor_large Y (stretch Y) h
    norm_num [Q];linarith
  intro p B n hp h4 hn hB hs
  have hj := v.road.bits
  have h₀ : k+b ≤ n/J := (Nat.le_div_iff_mul_le hj).mpr (by rw [mul_comm];omega)
  have hh := hk {n/J} (by simp;omega)
  rw [sum_singleton] at hh
  refine ⟨hp,h4,le_trans (show 8*Q ≤ (2:ℤ)^43 by decide)
    (pow_le_pow_right₀ (by decide) (by omega)),?_⟩
  intro a q ha hd hb
  apply local_access v hp h4 hB hs ha hd hb (i := n/J) (by omega)
    (Nat.mul_div_le n J) _ hh
  rw [mul_comm,add_mul,one_mul];exact (Nat.lt_div_mul_add hj).le

end Erdos195.Swell
