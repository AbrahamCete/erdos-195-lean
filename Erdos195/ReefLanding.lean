import Erdos195.ReefBeam

/-! # Landing in an aligned column -/

namespace Erdos195.Reef

variable {N : ℕ} {a : Guide N}

structure Landing (v : Beam a) (x f r : ℤ) where
  w : Beam a
  b : ℤ
  q : ℤ
  pos : 1 < q
  upper : q ≤ ratio N
  left : x < b
  near : b ≤ x+q
  first : f ∣ b-r
  step : f ∣ q
  base : w.r = v.u b
  scale : w.mesh = v.mesh*q

theorem shift (x r : ℤ) {q : ℤ} (hq : 0 < q) :
    ∃ b, x < b ∧ b ≤ x+q ∧ q ∣ b-r := by
  let b := x+1+(r-x-1)%q
  have := Int.emod_nonneg (r-x-1) hq.ne'
  have := Int.emod_lt_of_pos (r-x-1) hq
  refine ⟨b,by unfold b;omega,by unfold b;omega,-((r-x-1)/q),?_⟩
  have := Int.emod_add_mul_ediv (r-x-1) q
  rw [mul_neg]
  unfold b;omega

/-- An odd mesh allows a prescribed adjustment by any multiple of
four in block coordinates, without disturbing the chosen two bits. -/
theorem adjust {z : ℤ} (hz : Odd z) (m : ℕ) (u : ℤ) : ∃ t, (2:ℤ)^m ∣ z*t-u := by
  obtain ⟨e,he⟩ := hz
  have h : IsCoprime z (2:ℤ) := ⟨1,-e,by rw [he];ring⟩
  obtain ⟨s,t,hs⟩ := h.pow_right (n := m)
  exact ⟨s*u,-(t*u),by linear_combination u*hs⟩

namespace Beam
variable (v : Beam a)

theorem later (hk : N ∣ v.k) (x r : ℤ) : ∃ d : Landing v x 4 r, N ∣ d.w.k := by
  obtain ⟨u,hu⟩ := a.lift v.k (v.u r) hk
  obtain ⟨t,c,hc⟩ := adjust v.odd N u
  have he : 4 ≤ (2:ℤ)^N := by
    exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) a.size
  obtain ⟨b,hb,hb',z,hz⟩ := shift x (r+4*t) (by omega : 0 < (2:ℤ)^N)
  have heq : b = r+4*t+2^N*z := by omega
  have hlo : a.cost (v.k+N) (v.u b) ≤ allowance N := by
    have hh : (2:ℤ)^(v.k+N) ∣ v.u b-(v.u r+2^(v.k+2)*u) := by
      refine ⟨4*c+v.z*z,?_⟩
      unfold Beam.u mesh
      rw [heq,pow_add,pow_add]
      linear_combination 4*2^v.k*hc
    exact (a.congr hh).trans_le (hu.trans (v.tollAt r))
  let w : Beam a := ⟨v.k+N,v.z,v.u b,v.pos,v.small,v.odd,hlo⟩
  have hq : (4:ℤ) ∣ 2^N := pow_dvd_pow _ a.size
  refine ⟨⟨w,b,2^N,by omega,?_,hb,hb',?_,hq,rfl,?_⟩,dvd_add hk dvd_rfl⟩
  · exact le_mul_of_one_le_left (by positivity) (by decide : (1:ℤ) ≤ 2^33)
  · rw [heq,show r+4*t+2^N*z-r = 4*t+2^N*z by ring]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hq z)
  · change 2^(v.k+N)*v.z=2^v.k*v.z*2^N
    rw [pow_add];ring

end Beam

end Erdos195.Reef
