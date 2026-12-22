import Erdos195.JettyDesk

/-! # The complete comparison ticket from a thin, bounded-step tree -/

namespace Erdos195.Jetty
open Reef Flare Swell Shoal

variable {a : Guide 40} {p : Ranking} {x y O r f s : ℤ} {k C n D : ℕ}

theorem stride (k : ℕ) (hf : 0 < f) (hu : f ≤ fan) :
    ∃ (d : ℕ) (z : ℤ), d ≤ 73 ∧ 40 ∣ k+d ∧ 0 < z ∧ 2^d*z ≤ 2^73 ∧ Odd z ∧
      f ∣ 2^d*z := by
  obtain ⟨i,z,hi,hz,hb,ho,he⟩ := decompose hf (show f ≤ 2^33 by exact hu)
  obtain ⟨b,hb',ha⟩ := align (by decide : 0 < 40) (k+i)
  refine ⟨i+b,z,by omega,by rwa [←add_assoc],hz,?_,ho,?_⟩
  · rw [pow_add,mul_right_comm,←he]
    exact mul_le_mul hu (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hb')
      (by positivity) (by decide : (0:ℤ) ≤ fan)
  rw [pow_add,mul_right_comm,←he]
  exact dvd_mul_right _ _

theorem Desk.bridge (w : Desk p a k r O (n+1) C) (ha : Rich a)
    (hd : 4*(D:ℝ) ≤ Swell.factor^n*((2:ℤ)^bits 64 (n+1):ℤ))
    (hx : O ≤ x) (hf : 0 < f) (hu : f ≤ fan) (he : y-x ≤ D) (b : ℤ) :
    Connect p x y (2^80) f b := by
  obtain ⟨j,z,hj,hk,hz,hq,ho,hf'⟩ := stride k hf hu
  have hc : Connect p x y (2^80) (2^j*z) b := by
    apply Rill.band_join (w := 8) (by norm_num;omega) (by decide) (by positivity) he
    intro s L hs hl hv
    have h := w.dry (hx.trans hs.le) hj hk hz hq ho
    exact (h.grove (ha.shifted hk _ ho) _).transport hd hl hv
  intro hl left right
  exact hc hl (fun u h g i => left u h g (hf'.trans i))
    (fun u h g i => right u h g (hf'.trans i))

theorem Desk.ticket (w : Desk p a k r (x-100) (n+1) C) (ha : Rich a)
    (hd : 4*(D:ℝ) ≤ Swell.factor^n*((2:ℤ)^bits 64 (n+1):ℤ)) :
    Ticket p x D :=
  ticket_of_connect w.well (by decide) fun hx hf hu he => w.bridge ha hd hx hf hu he

end Erdos195.Jetty
