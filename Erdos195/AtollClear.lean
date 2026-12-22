import Erdos195.AtollRates
import Erdos195.ReefRays

/-! # A bounded odd alphabet at every stop of the relay -/

namespace Erdos195.Atoll
open Reef Tide

def credit (N : ℕ) := allowance N + (24*(N+80)+273)

structure Quiet {N : ℕ} (p : Ranking) (a : Guide N) (W : ℤ) : Prop where
  inj : Function.Injective p
  free : FourFree p
  still : ∀ (k : ℕ) (x z : ℤ), 0 < z → z ≤ colors → z%2 = 1 →
    a.cost k x ≤ credit N → W ≤ x → 2^N*(z*2^k) ≤ x → ¬Desc p x (z*2^k)

def Safe {N : ℕ} {a : Guide N} (v : Beam a) (W x : ℤ) :=
  2*W ≤ v.u x ∧ v.mesh*room N ≤ v.u x

variable {N : ℕ} {a : Guide N} {v : Beam a} {p : Ranking} {x W : ℤ}

private theorem factor (v : Beam a) {t : ℤ} (ht : 0 < t)
    (hu : t ≤ Rill.price coin*span N) (hh : Rill.Limited t (Rill.price coin)) :
    ∃ (j : ℕ) (z : ℤ), j ≤ 24*(N+80)+273 ∧ 0 < z ∧ z ≤ colors ∧ z%2=1 ∧
      v.mesh*t = z*2^(v.k+j) := by
  obtain ⟨b,i,hb,hb',eq⟩ := hh
  have he : v.z*b ≤ 2^273 :=
    le_trans (mul_le_mul v.small (hb'.trans count) hb.le (by positivity))
      (le_of_eq (pow_add (2:ℤ) 33 240).symm)
  obtain ⟨e,z,_,hz,hz',⟨c,hc⟩,he'⟩ := decompose (mul_pos v.pos hb) he
  have hd : (2:ℤ)^(e+i) ≤ v.z*t := by
    rw [eq,←mul_assoc,he',pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (show 1 ≤ z from hz)) (by positivity)
  have ht' := (mul_le_mul v.small hu ht.le (by positivity)).trans (price_span N)
  refine ⟨e+i,z,(pow_le_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp (hd.trans ht'),hz,
    hz'.trans he,by omega,?_⟩
  unfold Beam.mesh
  rw [eq,pow_add _ v.k,pow_add _ e]
  linear_combination 2^v.k*2^i*he'

theorem Quiet.well (h : Quiet p a W) (hs : Safe v W x) :
    Rill.Well (v.q p) x coin (span N) := by
  refine ⟨v.inj h.inj,v.free h.free,by decide,large N,?_⟩
  intro b t hb ht hu hh
  obtain ⟨j,z,hj,hz,hz',ho,he⟩ := factor v ht hu hh
  have ht' := v.mesh_pos
  have hi := mul_le_mul_of_nonneg_left
    (show x-b ≤ Rill.price coin*span N by omega) ht'.le
  rw [←v.sub] at hi
  have hn := one_le_pow₀ (by decide : (1:ℤ) ≤ 2) (n := N)
  have hv := (mul_le_mul_of_nonneg_left (reserved N) ht'.le).trans hs.2
  have hg := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ v.mesh*2^N)
  have hw := mul_le_mul_of_nonneg_right hn
    (mul_nonneg ht'.le (ht.le.trans hu))
  have hl : W ≤ v.u b := by linarith [hs.1]
  have hr : 2^N*(z*2^(v.k+j)) ≤ v.u b := by rw [←he];linarith
  have hc := (a.grow v.k j (v.u b)).trans (Nat.add_le_add (v.tollAt b) hj)
  have hf := h.still _ _ _ hz hz' ho hc hl hr
  rw [←he] at hf
  simpa only [Desc,Beam.q,v.move,show 2*(v.mesh*t)=v.mesh*(2*t) by ring] using hf

theorem Quiet.short (h : Quiet p a W) (hs : Safe v W x) :
    Flare.Access (v.q p) x 0 (far N) := by
  have w := (h.well hs).access plan (show 4 ≤ N+80 by omega)
    (by push_cast;unfold span;rw [pow_mul];exact le_rfl)
  push_cast at w
  unfold far
  rw [pow_mul]
  exact w

end Erdos195.Atoll
