import Erdos195.AtollClear

/-! # Fitting the relay to a guide with six free low bits -/

namespace Erdos195.Atoll
open Reef

variable {N : ℕ} {a : Guide N}

structure Flexible (a : Guide N) : Prop where
  size : 6 ≤ N
  lift : ∀ k r, N ∣ k → ∃ z, a.cost (k+N) (r+2^(k+6)*z) ≤ a.cost k r

theorem Flexible.rev (h : Flexible a) : Flexible a.rev := by
  refine ⟨h.size,fun k r hk => ?_⟩
  obtain ⟨z,hz⟩ := h.lift k (-r) hk
  exact ⟨-z,by change a.cost _ (-_) ≤ a.cost k (-r)
               rw [mul_neg,show -(r+ -(2^(k+6)*z)) = -r+2^(k+6)*z by ring];exact hz⟩

def Active (v : Beam a) :=
  N ∣ v.k ∨ a.cost v.k v.r ≤ Guide.cap N+3+33

/-- The first comparison uses the exact small mesh. The depth need
not be aligned until the second transfer. -/
theorem launch (v : Beam a) (hz : v.z=1) (ht : a.cost v.k v.r ≤ Guide.cap N+3)
    (x r : ℤ) {f : ℤ} (hf : 1 < f) (hu : f ≤ 2^33) :
    ∃ d : Landing v x f r, d.q=f ∧ Active d.w := by
  obtain ⟨i,z,hi,hz₁,hz₂,hz₃,he⟩ := decompose (by omega) hu
  obtain ⟨b,hb,hb',hs⟩ := shift x r (by omega : 0 < f)
  have hc : a.cost (v.k+i) (v.u b) ≤ Guide.cap N+3+33 := by
    have hu' : a.cost v.k (v.u b) = a.cost v.k v.r :=
      a.congr ⟨v.z*b,by unfold Beam.u Beam.mesh;ring⟩
    have := a.grow v.k i (v.u b);omega
  let w : Beam a := ⟨v.k+i,z,v.u b,hz₁,hz₂.trans hu,hz₃,hc.trans (by unfold allowance;omega)⟩
  refine ⟨⟨w,b,f,hf,?_,hb,hb',hs,dvd_refl _,rfl,?_⟩,rfl,.inr hc⟩
  · exact hu.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by decide : (1:ℤ) ≤ 2)))
  · change 2^(v.k+i)*z = 2^v.k*v.z*f
    rw [hz,he,pow_add];ring

private theorem reserve (h : Flexible a) (v : Beam a) (hv : Active v) (r : ℤ) :
    ∃ (m : ℕ) (u : ℤ), 6 ≤ m ∧ m ≤ N+6 ∧ N ∣ v.k+m ∧
      a.cost (v.k+m) (v.u r+2^(v.k+6)*u) ≤ allowance N := by
  rcases hv with hk|hc
  · obtain ⟨u,hu⟩ := h.lift v.k (v.u r) hk
    exact ⟨N,u,h.size,by omega,dvd_add hk dvd_rfl,hu.trans (v.tollAt r)⟩
  obtain ⟨m,hm,he⟩ := align (show 0<N by have := h.size;omega) (v.k+6)
  refine ⟨6+m,0,by omega,by omega,by rwa [←Nat.add_assoc],?_⟩
  have hh : a.cost v.k (v.u r)=a.cost v.k v.r :=
    a.congr ⟨v.z*r,by unfold Beam.u Beam.mesh;ring⟩
  rw [mul_zero,add_zero]
  have := a.grow v.k (6+m) (v.u r)
  unfold allowance;omega

theorem place (h : Flexible a) (v : Beam a) (hv : Active v) (x r : ℤ) :
    ∃ d : Landing v x 64 r, 10*d.q ≤ 4*strip N ∧ Active d.w := by
  obtain ⟨m,u,hm,hm',hk,hu⟩ := reserve h v hv r
  obtain ⟨t,c,hc⟩ := adjust v.odd m u
  have he : 64 ≤ (2:ℤ)^m := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hm
  obtain ⟨b,hb,hb',z,hz⟩ := shift x (r+64*t) (by omega : 0 < (2:ℤ)^m)
  have heq : b=r+64*t+2^m*z := by omega
  have hlo : a.cost (v.k+m) (v.u b) ≤ allowance N := by
    have hh : (2:ℤ)^(v.k+m) ∣ v.u b-(v.u r+2^(v.k+6)*u) := by
      refine ⟨64*c+v.z*z,?_⟩
      unfold Beam.u Beam.mesh
      rw [heq,pow_add,pow_add]
      linear_combination 64*2^v.k*hc
    exact (a.congr hh).trans_le hu
  let w : Beam a := ⟨v.k+m,v.z,v.u b,v.pos,v.small,v.odd,hlo⟩
  have hq : (64:ℤ) ∣ 2^m := pow_dvd_pow _ hm
  have hs := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hm'
  rw [pow_add] at hs
  have h₀ : (0:ℤ)<2^N := by positivity
  refine ⟨⟨w,b,2^m,by omega,?_,hb,hb',?_,hq,rfl,?_⟩,?_,.inl hk⟩
  · unfold ratio;omega
  · rw [heq,show r+64*t+2^m*z-r = 64*t+2^m*z by ring]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hq z)
  · change 2^(v.k+m)*v.z=2^v.k*v.z*2^m
    rw [pow_add];ring
  · change 10*(2:ℤ)^m ≤ 4*2^(N+9)
    rw [pow_add];omega

end Erdos195.Atoll
