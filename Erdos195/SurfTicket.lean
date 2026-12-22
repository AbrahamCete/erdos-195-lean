import Erdos195.SurfCapital
import Erdos195.SwellMeter

/-! # Long comparisons from stopping budgets -/

namespace Erdos195.Surf
open Shoal Rill Flare Swell

variable {b h n D : ℕ} {p : Ranking} {Z : Stop} {x : ℤ} {E : ℝ}

theorem Bureau.ticket (v : Bureau b h E) (hp : Function.Injective p) (h4 : FourFree p)
    (hs : 32*E*fan*Z.size ≤ 1)
    (hB : Veil p Z (x-100) (bits b (n+1)) (h+100))
    (hd : 4*(D:ℝ) ≤ Swell.factor^n*((2:ℤ)^bits b (n+1):ℤ)) : Ticket p x D := by
  have he := v.price
  have hh : Rill.price (2^36) ≤ 2^(h+100) :=
    (show Rill.price (2^36) ≤ 2^100 by decide).trans (pow_le_pow_right₀ (by decide) (by omega))
  have hz : Z.size < 1 := by
    norm_num [fan] at hs
    linarith [Z.size_nonneg,mul_le_mul_of_nonneg_right he.le Z.size_nonneg]
  apply ticket_of_connect (hB.clear hh (by decide) hp h4 hz) (by decide)
  intro y z f hy hf hf' h₀ r
  apply band_join (w := 8) _ (by decide) hf h₀
  intro s L hs' hL hu
  have hv : 32*E*(Z.pull s f).size ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Z.pull_size s hf) (by linarith)) ?_
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (f:ℝ) ≤ fan by exact_mod_cast hf') (by linarith)) Z.size_nonneg).trans hs
  have hf'' : f*2^h ≤ 2^(h+100) := by
    rw [pow_add,mul_comm (2^h)]
    exact mul_le_mul_of_nonneg_right (hf'.trans (by decide)) (by positivity)
  have hb : Veil (lane p s f) (Z.pull s f) 0 (bits b (n+1)) h := by
    apply hB.pull hf (by omega) hf''
    rw [zero_sub,mul_neg,pow_add _ (bits b (n+1)),pow_add _ (bits b (n+1))]
    linarith [mul_le_mul_of_nonneg_left hf'' (by positivity : 0 ≤ (2:ℤ)^bits b (n+1))]
  obtain ⟨_,ha,w⟩ := v.pool (laneInj hp _ hf) (laneFree h4 _ _) hv hb
  · exact w.transport ha hd hL hu
  exact (mul_le_mul_of_nonneg_right hf' (by decide)).trans (by decide)

end Erdos195.Surf
