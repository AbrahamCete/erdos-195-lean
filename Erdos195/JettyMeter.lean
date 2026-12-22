import Erdos195.JettyDam
import Erdos195.SwellMeter

/-! # Pricing the guided comparison service below the square root -/

namespace Erdos195.Jetty
open Branch Swell

/-- Enough surplus depth to pay one 40-bit rise in the price. -/
def boost := 40*(64*size)

theorem rate (b h L : ℕ) : Boost (meter b h L) 40 boost := by
  have hb : 40 ≤ boost := by decide
  refine ⟨by omega,hb,dvd_mul_right _ _,?_⟩
  intro k
  have ht : (meter b h L).rate (k+40) = boost+(meter b h L).rate k := by
    unfold meter minimum boost
    dsimp;ring
  have he : (2:ℤ)^(k+40) ≤ 2^boost*2^k := by
    rw [←pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  unfold Branch.fee
  rw [ht,pow_add (2:ℤ) boost]
  have hs : (meter b h L).scale = 10^26 := rfl
  rw [hs]
  linarith

end Erdos195.Jetty
