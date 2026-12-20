import Erdos195.WakeBudget

/-! # Accelerated subdivision with summable charges for all ancestors -/

namespace Erdos195.Wake
open Tide Chord Beacon

variable {w : Board} {G b u : ℤ} {n a T : ℕ}

private theorem reshape {B U : ℤ} (h : Cross w b u G)
    (e : B*(B*U) = b*(b*u)) : Cross w B U G := by
  unfold Tide.Cross
  rw [e]
  exact h

/-- Quadruple the budget scale but keep the same physical margin as
the ordinary child gate by putting the acceleration factor in `4*u`. -/
theorem reach (hp : Function.Injective w.p) (h4 : w.Sealed)
    (hg : 1 ≤ G) (hu : 1 ≤ u) (hg' : u*G ≤ 2*u^(2^n:ℕ))
    (hb : 64 + 1024*meter w (n+3) ≤ (b:ℝ)) :
    Cross w b (4*u) G := by
  have hb₀ : 64 ≤ b := by
    have := nonneg w (n+3)
    have : 64 ≤ (b:ℝ) := by linarith
    exact_mod_cast this
  induction n generalizing w b u G with
  | zero =>
    intro x y ho hz _ _ f hf
    have hpos : G ≤ b*(b*(4*u))*G := by
      have : 1 ≤ b*(b*(4*u)) := by
        have : 1 ≤ b*(4*u) := by nlinarith
        nlinarith
      simpa using mul_le_mul_of_nonneg_right this (by omega : 0 ≤ G)
    have := abs_le.mp hz
    norm_num at hg'
    have : G ≤ 2 := by nlinarith
    apply f.unit hp (by decide : (0:ℤ)<1) one (by decide) x y (y-x)
      ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by ring) ho _ hf
    rw [abs_le]; omega
  | succ n ih =>
    have hv : 1 ≤ 4*u := by omega
    refine cross_step hp h4 hg hb₀ ?_ hv ?_
    · have h₄ := at_mesh w (show 2 < n+1+3 by omega)
      norm_num at h₄
      have hh : 48*(((w.starts 4).card:ℝ)+1) ≤ (b:ℝ) := by linarith
      exact_mod_cast hh
    · intro z hz he r hr hr'
      have h₁ : u*z ≤ G := by
        have : 1 ≤ 4*b := by omega
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ u*z by positivity)
        linarith
      have h₂ := mul_le_mul_of_nonneg_left h₁ (by omega : 0 ≤ u)
      rw [pow_succ' 2 n,pow_mul,pow_two] at hg'
      apply reshape (b := 4*b) (u := 4*(u*u)) _ (by ring)
      refine ih (w := w.down r) (child_inj hp r) (h4.down r) hz
        (by nlinarith : 1 ≤ u*u) (by linarith) ?_ (by omega)
      rw [show n+1+3 = n+3+1 by omega] at hb
      have := child_meter w (n+3) r hr hr'
      push_cast; linarith

theorem payment {m : ℕ} (hw : Tide.Safe w)
    (hs : m+2 ≤ 2^n) (fit : Fit w a (2^(m+1))) (both : Both w a (2^(m+1)) T) :
    1/16 < meter w (n+3) := by
  by_contra! h
  have hr : Cross w 256 2 (2*↑(2^(m+1):ℕ)) := by
    apply reshape (b := 128) (u := 4*2) _ (by decide)
    apply reach (n := n) hw.1 hw.2 (by norm_cast; exact Nat.succ_le_of_lt (by positivity))
      (by decide) _ (by norm_num; linarith)
    have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hs
    push_cast
    rw [pow_succ' _ (m+1)] at this
    omega
  refine single ?_ fit hr (small_flat h) both
  rw [pow_succ',Nat.cast_mul,Nat.cast_ofNat]; omega

end Erdos195.Wake
