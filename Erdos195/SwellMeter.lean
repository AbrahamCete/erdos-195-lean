import Erdos195.SwellGear

/-! # Fitting the full comparison service below the current height -/

namespace Erdos195.Swell
open Shoal Branch

def minimum (b h L k : ℕ) := 64*(k+(b+h+L+size))

def meter (b h L : ℕ) : Budget where
  scale := 10^26
  rate := fun k => size*minimum b h L k
  mono := fun _ _ h => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _))
  cheap := cheap_mul (cheap_mul (cheap_linear _) _) _

variable {b h L k u i : ℕ} {a x r z X : ℤ}

theorem afford (hx : fee (meter b h L) k ≤ X) :
    ∃ u, minimum b h L k ≤ u ∧ 2^(size*u) ≤ X ∧ X < 2^(size*(u+1)) := by
  have hh : 2^(size*minimum b h L k) ≤ X := by
    refine le_trans ?_ hx
    unfold fee meter
    dsimp
    linarith [pow_pos (by decide : (0:ℤ)<2) k,
      pow_pos (by decide : (0:ℤ)<2) (size*minimum b h L k)]
  have he : ∃ n : ℕ, X < 2^(size*n) := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt X (by decide : (1:ℤ)<2)
    exact ⟨n,hn.trans_le (pow_le_pow_right₀ (by decide)
      (Nat.le_mul_of_pos_left _ (by decide : 0 < size)))⟩
  have hv := Nat.find_spec he
  have ha : minimum b h L k < Nat.find he := by
    by_contra! h
    exact hv.not_ge ((pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left size h)).trans hh)
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by omega)
  rw [hu] at hv
  exact ⟨u,by omega,le_of_not_gt (Nat.find_min he (show u < Nat.find he by omega)),hv⟩

private theorem cover_bits (hu : minimum b h L k ≤ u)
    (hi : i ≤ bits b (batch*(u+1)+1)+h) :
    L+(k+i+(k+i)/(notch-1))+(h+(k+i))+1 ≤ size*u := by
  unfold minimum bits size batch notch at *
  omega

theorem cover (hu : minimum b h L k ≤ u) (hx : 2^(size*u) ≤ 2^k*x+r)
    (ha : x-100-2^(bits b (batch*(u+1)+1)+h) ≤ a)
    (hz : 0 < z) (hb : z ≤ 2^h) (hi : i ≤ bits b (batch*(u+1)+1)+h) :
    (L:ℤ)*gear (k+i)*(z*2^(k+i)) ≤ 2^k*a+r := by
  let n := bits b (batch*(u+1)+1)+h
  have hl := cover_bits hu hi
  have hv := cover_bits hu (le_refl n)
  have hn : k+n+8 ≤ size*u := by
    have hh : 8 ≤ n := by unfold n bits batch;omega
    refine le_trans ?_ hv
    exact le_trans (Nat.add_le_add (show k+n ≤ L+(k+n+(k+n)/(notch-1)) from
      le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
      (show 8 ≤ h+(k+n) from hh.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))))
      (Nat.le_succ _)
  have hm : 100 ≤ (2:ℤ)^n := le_trans (show (100:ℤ) ≤ 2^7 by decide)
    (pow_le_pow_right₀ (by decide) (by unfold n bits batch;omega))
  have hs : 2*(2^k*(x-a)) ≤ (2:ℤ)^(size*u) := by
    refine le_trans ?_ (pow_le_pow_right₀ (by decide) hn)
    rw [pow_add,pow_add]
    change x-100-2^n ≤ a at ha
    nlinarith [mul_le_mul_of_nonneg_left (show x-a ≤ 2*2^n by omega)
      (by positivity : 0 ≤ (2:ℤ)^k),mul_nonneg (by positivity : 0 ≤ (2:ℤ)^k)
        (by positivity : 0 ≤ (2:ℤ)^n)]
  have hp : (L:ℤ) ≤ 2^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have ht : 2*((L:ℤ)*gear (k+i)*(z*2^(k+i))) ≤ 2^(size*u) := by
    refine le_trans ?_ (pow_le_pow_right₀ (by decide) hl)
    rw [pow_succ',pow_add (2:ℤ) (L+_),pow_add (2:ℤ) L,pow_add (2:ℤ) h]
    unfold gear;push_cast
    gcongr
  linarith

end Erdos195.Swell
