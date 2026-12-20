import Erdos195.HarbourCredit

/-!
# Growing a support or producing a burst

For any missing word c of low enough cost, the successor class
of b gives many reflected pairs already in the smaller pool.
-/

namespace Erdos195.Harbour

open Sieve Ray

structure Scale (A : Angle) (V C : ℕ) (u : ℕ → ℕ) (h t : ℕ) : Prop where
  room : C*(2*A.width) < 2^h
  wide : V ≤ 2^t
  high : h ≤ u t
  low : u t ≤ t

variable {A : Angle} {V C h t p : ℕ} {u : ℕ → ℕ} {D : Set ℕ} {e : Preference} {F : Set ℤ}
  {c : ℤ} {v : ℝ}

theorem Angle.one (A : Angle) : 1 ≤ A.width := by
  have := A.pos
  unfold Angle.width
  omega

theorem Scale.long (s : Scale A V C u h t) (hm : Monotone u)
    (hp : A.width ≤ p) (hp' : p < 2*A.width)
    (hc : (p:ℤ)*2^t < c) (hu : c ≤ (p+1:ℤ)*2^t) :
    V < c ∧ u t-h ≤ u c.natAbs.log2 ∧
    C*c.natAbs < 2^(t-(u t-h))*2^u c.natAbs.log2 := by
  have hp₀ : (1:ℤ) ≤ p := by exact_mod_cast A.one.trans hp
  have hp₁ := mul_le_mul_of_nonneg_right hp₀ (show (0:ℤ) ≤ 2^t by positivity)
  rw [one_mul] at hp₁
  have hh : (V:ℤ) ≤ 2^t := by exact_mod_cast s.wide
  have hz : 0 ≤ c := by omega
  have ht : 2^t ≤ c.natAbs := by
    have hh' : (2:ℤ)^t ≤ c.natAbs := by omega
    exact_mod_cast hh'
  have hv : u t ≤ u c.natAbs.log2 := hm ((Nat.le_log2 (by omega)).mpr ht)
  refine ⟨by omega,by omega,?_⟩
  have hh' : c.natAbs ≤ (p+1)*2^t := by
    have h₀ : (c.natAbs:ℤ) ≤ (p+1:ℤ)*2^t := by omega
    exact_mod_cast h₀
  calc
    _ ≤ C*((2*A.width)*2^t) :=
      Nat.mul_le_mul_left _ (hh'.trans (Nat.mul_le_mul_right _ hp'))
    _ < 2^h*2^t := by
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right s.room (by positivity)
    _ = 2^(t-(u t-h))*2^u t := by
      rw [← pow_add,← pow_add,show h+t = t-(u t-h)+u t by
        have := s.high
        have := s.low
        omega]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hv)

theorem push (s : Scale A V C u h t) (hm : Monotone u)
    (hn : ¬Burst A V C D u e F) (hp : A.width ≤ p) (hp' : p < 2*A.width)
    (hv : v ≤ 1) (pool : Pool D e F (u t-h) (p*2^t) v) :
    Pool D e F (u t-h) ((p+1:ℤ)*2^t) (v-fee D (u t-h)) := by
  intro c hc₀ hc hu
  by_cases hh : c ≤ (p:ℤ)*2^t
  · exact pool c hc₀ hh (by linarith [fee_pos D (u t-h)])
  have ht := lt_of_not_ge hh
  by_contra miss
  apply hn
  obtain ⟨hV,h₁,h₂⟩ := s.long hm hp hp' ht hc
  have hj : label D e c (u t-h) + 1 < 2^(mask D (u t-h)).card := spare (by linarith)
  obtain ⟨k,b,hk,hl,hb⟩ := train (t := t) (Nat.sub_le _ _ |>.trans s.low) c (A.base c) hj
  refine ⟨c,b,k,u t-h,2^(t-(u t-h)),hV,hl,h₁,h₂,?_⟩
  intro j hj
  let z := b+2^(u t-h)*j
  obtain ⟨hz,hz',sk,ho,he⟩ := hb j hj
  obtain ⟨ha,hb',hc',hpz,slot⟩ := A.geometry hp s.wide ht hc hz hz'
  have hw : upper D e z (u t-h) ≤ v := by rw [up_one he]; linarith
  have hw' := (earlier sk.third ((sk.order_third _).mpr ho) hk _).trans hw
  exact ⟨ha,hb',hc',slot,pool _ (by omega) (by omega) hw',
    pool _ (by omega) hpz hw,miss,hk,sk,ho⟩

end Erdos195.Harbour
