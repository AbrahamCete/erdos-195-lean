import Erdos195.Colours

/-!
# Large grids of terminal pairs

The first preferred edge over the zero low word supplies a whole cell
in which the two tails give conflicting constraints. Both projections
of the grid are progressions of the same length and the same step.
-/

namespace Erdos195.Thin

open Island Ray

variable {K J : ℕ} {e : Preference} {x : ℤ}

/-- The first bit after the low word wins, so all points agreeing through
    the end of the variable-width second word have the same height. -/
theorem favoured_cell (h : key e x K = false) (hj : J = width K e x)
    (hJ : 0 < J) (z : ℤ) :
    height K e (2^(K+J)*z+x) = height K e x := by
  let y := (2:ℤ)^(K+J)*z+x
  have hh (j : ℕ) (hg : j < K+J) : key e y j = key e x j := key_below e hg _ _
  have hl : index e K y = index e K x := by
    have hc : lowCode e K y = lowCode e K x := by
      apply ofLex.injective
      funext j
      exact hh j (by omega)
    unfold index
    rw [hc]
  have hw : width K e y = width K e x := by unfold width; rw [hl]
  have ho : offset K J e y = offset K J e x := by
    have hc : middle K J e y = middle K J e x := by
      apply ofLex.injective
      funext j
      exact hh (K+j) (by omega)
    unfold offset
    rw [hc]
  have zero (u : ℤ) (hu : key e u K = false) : skip K (2^J) e u = 0 := by
    by_contra hn
    have hb := before_skip (by omega : 0 < skip K (2^J) e u)
    simp [hu] at hb
  change level K (width K e y) e y = level K (width K e x) e x
  rw [hw,← hj]
  unfold level
  rw [zero x h,zero y ((hh K (by omega)).trans h),ho]

/-- At each grid pair both points are current. Their order is irrelevant
    for the obstruction: each direction has a forward pair in a later stage. -/
structure Pair (p : Plan) (i : ℕ) (a b : ℤ) : Prop where
  tie : p.H i a = p.H i b
  first : 15*(p.V i a:ℤ) ≤ a ∧ a ≤ 16*(p.V i a:ℤ)
  second : (p.K i:ℤ) < b ∧ b ≤ (p.V i a:ℤ)
  spin : code (p.e i) b < code (p.e i) a

namespace Plan

variable (p : Plan) (i : ℕ)

theorem grid (hs : p.Ordinary) : ∃ A B P : ℤ, 0 < P ∧ ∀ u v : ℕ, u ≤ i → v ≤ i →
    Pair p i (A+u*P) (B+v*P) := by
  let k := p.K i
  let m := (2:ℤ)^k
  let J := width k (p.e i) m
  let t := k+J
  let q := (2:ℤ)^t
  let h := p.H i m
  let V := (p.V i m:ℤ)
  have hk : 100+i ≤ k := p.big i
  have hj : k ≤ J := (width_bound k (p.e i) m).1
  have hj' : J < h := by
    unfold h
    rw [hs]
    exact Nat.lt_two_pow_self.trans_le (height_range k (p.e i) m).1
  have hm : 2*(k:ℤ) < m := by unfold m; exact_mod_cast modulus_large (p.depth i)
  have hq : 2*m ≤ q := by
    calc
      _ = 2^(k+1) := by unfold m; rw [pow_succ,mul_comm]
      _ ≤ _ := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by unfold t; omega)
  have hpow : V = 2^(16*h) := by simp [V,Plan.V,scale,h]
  have hv : 4*2^J*q ≤ V := by
    rw [hpow]
    calc
      _ = 2^(2+J+t) := by unfold q; rw [pow_add _ (2+J) t,pow_add _ 2 J]; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by unfold t; omega)
  have small (z : ℕ) (hz : z ≤ i) : 2*q*z+2*q ≤ V := by
    have h' : (z:ℤ)+1 ≤ 2^J := by
      have := Nat.lt_two_pow_self (n := J)
      exact_mod_cast (show z+1 ≤ 2^J by omega)
    calc
      _ = 2*q*(z+1:ℤ) := by ring
      _ ≤ 2*q*2^J := mul_le_mul_of_nonneg_left h' (by omega)
      _ ≤ 4*2^J*q := by
        rw [show 2*q*2^J = 2*((2:ℤ)^J*q) by ring, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by decide) (mul_nonneg (by positivity) (by omega))
      _ ≤ _ := hv
  have hbit : key (p.e i) m k = false := by
    have he : p.e i k 0 = 1 := by
      change nextPref (p.seed i) k k k 0 = 1
      simp only [nextPref,lt_self_iff_false,ite_false,current]
      rw [ite_eq_left (show 0+(k:ℤ) < 2^k by unfold m at *; omega)]
      rfl
    have hn : m ≠ 0 := by omega
    change decide (m/m%2 ≠ p.e i k (m%m)%2) = false
    rw [Int.ediv_self hn,Int.emod_self,he]
    decide
  have agree (z : ℤ) : p.H i (q*z+m) = h := by
    unfold h
    rw [hs,hs]
    exact favoured_cell hbit (J := J) rfl (by omega) z
  have hdiv : 2*q ∣ V := by
    rw [hpow,show 2*q = 2^(t+1) by unfold q; rw [pow_succ,mul_comm]]
    exact pow_dvd_pow _ (by unfold t; omega)
  obtain ⟨d,hd⟩ := hdiv
  refine ⟨15*V+m,q+m,2*q,by omega,?_⟩
  intro u v hu hv
  have ha : 15*V+m+(u:ℤ)*(2*q) = q*(2*(15*d+u))+m := by rw [hd]; ring
  have hb : q+m+(v:ℤ)*(2*q) = q*(2*v+1)+m := by ring
  have hh : p.V i (15*V+m+(u:ℤ)*(2*q)) = p.V i m := by
    rw [ha]
    exact congrArg scale (agree _)
  constructor
  · rw [ha,hb,agree,agree]
  · rw [hh]
    have := small u hu
    have : 0 ≤ 2*q*u := mul_nonneg (by omega) (by omega)
    rw [mul_comm (u:ℤ)]
    unfold V at *
    omega
  · rw [hh]
    have := small v hv
    have : 0 ≤ 2*q*v := mul_nonneg (by omega) (by omega)
    rw [mul_comm (v:ℤ)]
    change (k:ℤ) < _ ∧ _ ≤ V
    omega
  · have he : p.e i t m = 1 := by
      change nextPref (p.seed i) k k t m = 1
      have hk' : ¬t < k := by unfold t; omega
      simp only [nextPref,hk',ite_false,current]
      rw [ite_eq_left (show m+(k:ℤ) < 2^t by change m+k < q; omega)]
      rfl
    rw [ha,hb]
    apply (code_split (p.e i) t m (a := 2*v+1) (b := 2*(15*d+u)) (by omega)).mpr
    rw [bit_canonical _ t (by omega : 0 ≤ m) (show m < 2^t by change m < q; omega),he]
    omega

end Plan

end Erdos195.Thin
