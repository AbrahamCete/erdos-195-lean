import Erdos195.StackRenew

/-! # Predicting two narrow windows before their orientations are known -/

namespace Erdos195.Stack

variable {V R H U T B : ℤ} {K s m L w : ℕ}

theorem Narrow.upper (hs : Narrow R H U) (hr : 64 ≤ R) : U ≤ 2*H := by
  have := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hs.le)
  linarith [hs.pos,hs.width]

def front (w : ℕ) (B T : ℤ) := (2:ℤ)^(w+2)*(2*B-2*T)+T
def back (w : ℕ) (B : ℤ) := (2:ℤ)^(w+2)*(2*B)

structure Order (R U D E : ℤ) : Prop where
  large : R*(2*U) ≤ D
  narrow : Narrow R D E
  next : Narrow R (2*D-2*U) (2*E)
  scale : R*(2*U) ≤ 2*D-2*U

theorem predict (c : Kit K s m L V R) (hr : R ≤ (2:ℤ)^w)
    (ht : 1 ≤ T) (hh : R*T ≤ H) (hs : Narrow R H U) (hb : Shell H U B) :
    Order R U (front w B T) (back w B) := by
  let d := (2:ℤ)^(w+2)
  change Order R U (d*(2*B-2*T)+T) (d*(2*B))
  have h₀ := c.big
  have h₁ := hs.le
  have h₂ := hs.upper c.big
  have h₃ := hb.1
  have h₄ := mul_le_mul_of_nonneg_right h₀ (by omega : 0 ≤ T)
  have hd : 4*R ≤ d := by unfold d; rw [pow_add]; linarith
  have hd' : d*B ≤ d*(2*B-2*T)+T := by
    have := mul_le_mul_of_nonneg_left (show B ≤ 2*B-2*T by omega) (by omega : 0 ≤ d)
    omega
  have hL : R*(2*U) ≤ d*B := by
    have := mul_le_mul_of_nonneg_left (show 2*U ≤ 4*B by omega) (by omega : 0 ≤ R)
    linarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ B by omega)]
  have he := mul_le_mul_of_nonneg_right h₀ (by omega : 0 ≤ 2*U)
  have hF := mul_le_mul_of_nonneg_left (show R*T ≤ B by omega) (by omega : 0 ≤ d)
  have hei : R*(d*(2*B)-(d*(2*B-2*T)+T)) ≤ 2*(d*(2*B-2*T)+T) := by
    linarith
  have hbt : d*(2*B-2*T)+T ≤ d*(2*B) := by
    nlinarith
  refine ⟨by linarith,⟨by linarith, hbt, by linarith⟩,
    ⟨by linarith, by linarith, by linarith⟩,by linarith⟩

end Erdos195.Stack
