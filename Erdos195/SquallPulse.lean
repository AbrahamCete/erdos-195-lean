import Erdos195.SquallPack
import Erdos195.BillowGauge

/-! # Universal pulse selection for every injective clock -/

namespace Erdos195.Squall
open Filter Erdos195.Span

variable {p : Ranking} {X T B k b : ℕ} {F : ℕ → ℝ}

theorem mass_blank (p : Ranking) (T X : ℕ) :
    mass p blank T X = Outward.density p T X := by
  simp [mass,tick,count,blank,Outward.density,Outward.mass]

theorem Pulse.center (h : Pulse p (2^k) (2^b)) (hp : Function.Injective p)
    (against : Outward.Against p) :
    ∃ z, Billow.Center (fun i => p i) (2^k) z (2^b) := by
  obtain ⟨T,ht⟩ := h
  rw [mass_blank,mass_blank] at ht
  have hh : Outward.density p T (2*2^k) + 1/(↑(2^b:ℕ):ℝ) < Outward.density p T (2^k) :=
    lt_of_le_of_lt (by gcongr;norm_num) ht
  obtain ⟨z,hz⟩ := Billow.dip (by positivity) hh
  exact ⟨z,hz.center hp against⟩

theorem threshold {a c δ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hd : 512*(1/a+1/c)<δ) (hu : δ ≤ 1) :
    ∃ b : ℕ, (2:ℝ)^b < a ∧ (2:ℝ)^b < c ∧ 256/(2:ℝ)^b < δ := by
  classical
  have hδ : 0 < δ := lt_trans (by positivity) hd
  have he := pow_unbounded_of_one_lt (256/δ) (by norm_num : 1<(2:ℝ))
  have hg := Nat.find_spec he
  cases h : Nat.find he with
  | zero =>
    rw [h,pow_zero,div_lt_iff₀ hδ] at hg
    linarith
  | succ i =>
    have hl := le_of_not_gt (Nat.find_min he (show i < Nat.find he by omega))
    rw [h] at hg
    have hh : (2:ℝ)^(i+1) ≤ 512/δ := by
      rw [pow_succ,div_eq_mul_inv]
      rw [div_eq_mul_inv] at hl
      linarith
    have fit (x : ℝ) (hx : 0 < x) (h : 512*(1/x)<δ) : (2:ℝ)^(i+1) < x := by
      apply hh.trans_lt
      rw [div_lt_iff₀ hδ]
      rw [←mul_div_assoc,mul_one,div_lt_iff₀ hx] at h
      rwa [mul_comm]
    refine ⟨i+1,fit a ha ?_,fit c hc ?_,?_⟩
    · linarith only [hd,one_div_pos.mpr hc]
    · linarith only [hd,one_div_pos.mpr ha]
    · rw [div_lt_iff₀ (by positivity)]
      rwa [div_lt_iff₀ hδ,mul_comm] at hg

theorem pulse (hp : Function.Injective p) (hf : ∀ i, 0 < F i)
    (hs : Summable (fun i => 1/F i)) (J C r : ℕ) :
    ∃ k ≥ J, ∃ b : ℕ, (2:ℝ)^b < F k ∧ 2^b < k^2 ∧ C * (2^b)^r < 2^k ∧
      Pulse p (2^k) (2^b) := by
  obtain ⟨K,room⟩ := Billow.margin C r
  let f (k : ℕ) := 512*(1/F k+1/(k:ℝ)^2)
  have ss : Summable f :=
    (hs.add (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))).mul_left _
  have g : ¬Walk p (fun _ => blank) f := fun h =>
    heat hp (fun i => by have := hf i;unfold f;positivity) h ss
  rw [Walk,eventually_atTop] at g
  push Not at g
  obtain ⟨k,hk,T,h⟩ := g (J+K+1)
  have kp : 0 < k := by omega
  rw [pow_succ' (2:ℕ) k] at h
  have hu : mass p blank T (2^k) ≤ 1 := by
    rw [mass_blank]
    exact Outward.density_le _ _ (by positivity)
  have hv : 0 ≤ mass p blank T (2*2^k) := by unfold mass;positivity
  obtain ⟨b,ha,hc,hd⟩ := threshold (hf k) (show (0:ℝ)<(k:ℝ)^2 by positivity)
    (lt_sub_iff_add_lt'.mpr h) (by linarith)
  have sm : 2^b < k^2 := by exact_mod_cast hc
  refine ⟨k,by omega,b,ha,sm,lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left sm.le r)) (room _ (by omega)),T,?_⟩
  push_cast
  linarith

theorem select (hp : Function.Injective p) (h4 : Surge.TailFree p) (hf : ∀ i, 0 < F i)
    (hs : Summable (fun i => 1/F i)) (J N C r : ℕ) :
    ∃ k ≥ J, ∃ b : ℕ, (2:ℝ)^b < F k ∧ 2^b < k^2 ∧ C * (2^b)^r < 2^k ∧
      (∀ i : ℕ, 2^k ≤ i → N ≤ p i) ∧ Protected p (↑(2^k:ℕ)) ∧ Pulse p (2^k) (2^b) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (protected_tail h4)
  obtain ⟨R,hR⟩ := radius hp N
  obtain ⟨k,hk,b,ha,hc,hd,ht⟩ := pulse hp hf hs (J+K+R) C r
  refine ⟨k,by omega,b,ha,hc,hd,?_,hK k (by omega),ht⟩
  intro i hi
  have := Nat.lt_two_pow_self (n := k)
  exact hR _ (by omega)

end Erdos195.Squall
