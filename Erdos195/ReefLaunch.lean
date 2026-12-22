import Erdos195.ReefLanding

/-! # The initial mesh can have any of the small odd factors -/

namespace Erdos195.Reef
open Branch

theorem decompose {f : ℤ} {B : ℕ} (hf : 0 < f) (hu : f ≤ 2^B) :
    ∃ (i : ℕ) (z : ℤ), i ≤ B ∧ 0 < z ∧ z ≤ f ∧ Odd z ∧ f=2^i*z := by
  obtain ⟨i,z,hz,he⟩ := Nat.exists_eq_two_pow_mul_odd (show f.toNat ≠ 0 by omega)
  have he' : f = 2^i*(z:ℤ) := by
    rw [← Int.toNat_of_nonneg hf.le,he]
    push_cast; rfl
  have hp : 0 < (z:ℤ) := pos_of_mul_pos_right (by rw [←he'];exact hf : 0 < 2^i*(z:ℤ))
    (by positivity)
  have hw : (2:ℤ)^i ≤ f := he' ▸ le_mul_of_one_le_right (by positivity) (by omega)
  exact ⟨i,z,(pow_le_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp (hw.trans hu),
    hp,by rw [he'];exact le_mul_of_one_le_left hp.le (one_le_pow₀ (by decide)),
    by exact_mod_cast hz,he'⟩

theorem align {N : ℕ} (hn : 0 < N) (k : ℕ) : ∃ b, b ≤ N ∧ N ∣ k+b := by
  refine ⟨N-k%N,by omega,k/N+1,?_⟩
  rw [mul_add,mul_one]
  have := Nat.mod_add_div k N
  have := Nat.mod_lt k hn
  omega

namespace Beam
variable {N : ℕ} {a : Guide N} (v : Beam a)

theorem first (hz : v.z=1) (ht : a.cost v.k v.r ≤ Guide.cap N+3)
    (x r : ℤ) {f : ℤ} (hf : 1 < f) (hu : f ≤ 2^33) : ∃ l : Landing v x f r, N ∣ l.w.k := by
  obtain ⟨i,z,hi,hz₁,hz₂,hz₃,he⟩ := decompose (by omega) hu
  obtain ⟨d,hd,hk⟩ := align (show 0 < N by have := a.size;omega) (v.k+i)
  let q := f*2^d
  have hq : 1 < q := hf.trans_le
    (le_mul_of_one_le_right (by omega) (one_le_pow₀ (by decide : (1:ℤ) ≤ 2)))
  obtain ⟨b,hb,hb',hs⟩ := shift x r (by omega : 0 < q)
  have hh : a.cost (v.k+i+d) (v.u b) ≤ allowance N := by
    have hu' : a.cost v.k (v.u b) = a.cost v.k v.r :=
      a.congr ⟨v.z*b,by unfold u mesh;ring⟩
    rw [add_assoc]
    have := a.grow v.k (i+d) (v.u b)
    unfold allowance;omega
  let w : Beam a := ⟨v.k+i+d,z,v.u b,hz₁,hz₂.trans hu,hz₃,hh⟩
  have hdv : f ∣ q := dvd_mul_right _ _
  refine ⟨⟨w,b,q,hq,?_,hb,hb',hdv.trans hs,hdv,rfl,?_⟩,hk⟩
  · exact mul_le_mul hu (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hd)
      (by positivity) (by positivity)
  · change 2^(v.k+i+d)*z = 2^v.k*v.z*(f*2^d)
    rw [hz,he,pow_add,pow_add];ring

end Beam

end Erdos195.Reef
