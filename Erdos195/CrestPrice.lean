import Erdos195.CrestSelect

/-! # Crossings priced by the size of the drop, not by the ambient octave -/

namespace Erdos195.Crest
open Erdos195.Gale Erdos195.Squall Finset

open Filter

/-- Auxiliary resolution for a dip at price 2^b. -/
def logSize (b : ℕ) := Nat.log 2 (b+64)+1

def factor (b : ℕ) := 2^logSize b

def scale (b : ℕ) := b+44+logSize b

def Ready (k b : ℕ) := scale b+(scale b+1)*(3*scale b+14) ≤ k

def width (k b : ℕ) := 2^(k-(scale b+logSize b+8))

def mesh (k b : ℕ) := 256*width k b*factor b

variable {k b : ℕ}

theorem factor_size (b : ℕ) : b+64 < factor b ∧ factor b ≤ 2*(b+64) := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide : 1 < 2) _,?_⟩
  unfold factor logSize
  rw [pow_succ,mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by omega))

theorem resolution (b : ℕ) : scale b+1 ≤ 2*factor b := by
  have hh : logSize b < factor b := Nat.lt_two_pow_self
  unfold scale
  have := (factor_size b).1
  omega

theorem scale_eq (b : ℕ) : 2^scale b = 2^44*2^b*factor b := by
  unfold scale factor
  rw [pow_add,pow_add,mul_comm (2^b)]

theorem Ready.split (h : Ready k b) : 2^k = 2^scale b*mesh k b := by
  unfold Ready at h
  have t : scale b+logSize b+8 ≤ k := by
    have hh : logSize b ≤ scale b := by unfold scale;omega
    nlinarith
  unfold mesh width factor
  calc
    _ = 2^(scale b+(8+(k-(scale b+logSize b+8))+logSize b)) := by congr 1;omega
    _ = _ := by simp only [pow_add,show (2:ℕ)^8=256 by decide]

theorem Ready.size (h : Ready k b) :
    2^52*2^b*factor b^2*width k b = 2^k ∧ 2^k ≤ 2^54*2^b*(b+64)^2*width k b := by
  rw [h.split,scale_eq,mesh]
  refine ⟨by ring,?_⟩
  calc
    _ = 2^52*2^b*factor b^2*width k b := by ring
    _ ≤ 2^52*2^b*(2*(b+64))^2*width k b := by have := (factor_size b).2;gcongr
    _ = _ := by ring

theorem Ready.meshes (h : Ready k b) :
    4*width k b ≤ #(Strait.rough (mesh k b) (2^scale b)) := by
  have hD : 2^((scale b+1)*(3*scale b+14)) ≤ mesh k b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^scale b by positivity)
    rw [←pow_add,←h.split]
    exact Nat.pow_le_pow_right (by decide) h
  have w := Strait.many (show 0 < scale b by unfold scale;omega) hD
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 32*(scale b+1) by omega)
  refine le_trans ?_ w
  unfold mesh
  calc
    _ ≤ 32*(2*factor b)*(4*width k b) := by have := resolution b;gcongr
    _ = _ := by ring

theorem enough : ∀ᶠ k : ℕ in atTop, ∀ b : ℕ, 2^b < k^2 → Ready k b := by
  obtain ⟨J,c⟩ := Billow.margin 1024 1
  filter_upwards [eventually_ge_atTop (2^(J+128))] with k hk
  intro b hb
  have kp := lt_of_lt_of_le (by positivity) hk
  let z := Nat.log 2 k
  have hz : J+128 ≤ z := Nat.le_log_of_pow_le (by decide) hk
  have hz' : 1024*z^2 ≤ k := by
    have h := c z (by omega)
    rw [pow_one] at h
    exact h.le.trans (Nat.pow_log_le_self _ (by positivity))
  have hb' : b ≤ (z+1)*2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact hb.le.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) k).le _)
  have hh : scale b ≤ 6*z := by
    have := Nat.log_lt_self 2 (show b+64 ≠ 0 by omega)
    unfold scale logSize
    omega
  unfold Ready
  calc
    _ ≤ 6*z+(6*z+1)*(3*(6*z)+14) := by gcongr
    _ ≤ 1024*z^2 := by nlinarith
    _ ≤ k := hz'

end Erdos195.Crest
