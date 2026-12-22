import Erdos195.ReefLaunch

/-! # The two subintervals used by a guided relay -/

namespace Erdos195.Reef
open Direction Flare

namespace Landing
variable {N : ℕ} {a : Guide N} {v : Beam a} {x f r y W : ℤ} (d : Landing v x f r)

theorem atPoint (i : ℤ) : d.w.u i = v.u (d.b+d.q*i) := by
  rw [Beam.move];change d.w.r + d.w.mesh*i = _
  rw [d.scale,d.base,mul_assoc]

theorem residue (i : ℤ) : f ∣ d.b+d.q*i-r := by
  rw [show d.b+d.q*i-r = d.b-r+d.q*i by ring]
  exact dvd_add d.first (dvd_mul_of_dvd_left d.step i)

theorem under (hs : v.Safe W x) (hc : v.Close x y)
    (hy : reach N*reach N < y-x) {i : ℤ} (hi : 0 ≤ i) : d.w.Safe W i := by
  have hq := d.pos
  have h₀ := mul_nonneg (by omega : 0 ≤ d.q) hi
  have hh : v.u x ≤ d.w.u i := by
    rw [d.atPoint];exact v.mono (by have := d.left;omega)
  refine ⟨hs.1.trans hh,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left d.upper (by have := room_big N;omega : 0 ≤ room N)
  have he : 32*(d.q*room N) ≤ y-x := by linarith [margin N]
  have hw := mul_le_mul_of_nonneg_left he v.mesh_pos.le
  unfold Beam.Close at hc
  rw [v.sub] at hc
  rw [d.scale]
  linarith

theorem inside (hc : v.Close x y) {i j : ℤ} (hi : 0 ≤ i) (hj : d.b+d.q*j ≤ y) :
    d.w.Close i j := by
  have hq := d.pos
  have h₀ := mul_nonneg (by omega : 0 ≤ d.q) hi
  have hh := v.mono (show x ≤ d.b+d.q*i by have := d.left;omega)
  unfold Beam.Close at *
  rw [d.atPoint,d.atPoint]
  linarith [v.mono hj]

theorem shorter {i j : ℤ} (hi : 0 ≤ i) (hij : i < j) (hj : d.b+d.q*j ≤ y) :
    j-i < y-x := by
  have := d.left
  have := le_mul_of_one_le_left (show 0 ≤ j by omega) d.pos.le
  omega

/-- Two launch sites and four landings. The new comparison starts
strictly to the right of the old one and the physical gap shrinks. -/
theorem passage {p : Ranking} {H F : ℤ} (w : Corridor (Earlier (d.w.q p)) 0 F)
    (hu : 5*d.q ≤ H) (hl : x+4*H < y) :
    ∃ i j : ℤ, 0 ≤ i ∧ i < j ∧ i%2 ≠ j%2 ∧
      d.b+d.q*i ≤ x+2*H ∧ y-2*H ≤ d.b+d.q*j ∧ d.b+d.q*j < y ∧
      d.w.q p i < d.w.q p (i+1) ∧ d.w.q p (j-2) < d.w.q p j := by
  have hb := d.near
  have hp := d.pos
  let t := (y-d.b-1)/d.q
  have ht := Int.emod_add_mul_ediv (y-d.b-1) d.q
  have := Int.emod_nonneg (y-d.b-1) (by omega : d.q ≠ 0)
  have := Int.emod_lt_of_pos (y-d.b-1) (by omega : 0 < d.q)
  have fit : y-d.q ≤ d.b+d.q*t ∧ d.b+d.q*t < y := by unfold t;omega
  have ht' : 5 ≤ t := le_of_mul_le_mul_left (by omega : d.q*5 ≤ d.q*t) (by omega)
  obtain ⟨i,j,hi,hu',hj,hv,ho,hr,hw⟩ := Relay.ends w ht'
  have h₁ := mul_le_mul_of_nonneg_left hu' (by omega : 0 ≤ d.q)
  have h₂ := mul_le_mul_of_nonneg_left hj (by omega : 0 ≤ d.q)
  have h₃ := mul_le_mul_of_nonneg_left hv (by omega : 0 ≤ d.q)
  rw [mul_sub] at h₂
  exact ⟨i,j,by omega,by omega,by omega,by omega,by omega,by omega,hr,hw⟩

theorem ends {p : Ranking} (h : Quiet p a W) (hs : v.Safe W x) (hc : v.Close x y)
    (hy : reach N*reach N < y-x) (hl : x+4*wide N < y) :
    ∃ i j : ℤ, 0 ≤ i ∧ i < j ∧ i%2 ≠ j%2 ∧
      d.b+d.q*i ≤ x+2*wide N ∧ y-2*wide N ≤ d.b+d.q*j ∧ d.b+d.q*j < y ∧
      d.w.q p i < d.w.q p (i+1) ∧ d.w.q p (j-2) < d.w.q p j :=
  d.passage (d.w.band h (d.under hs hc hy le_rfl) (by have := wide_big N;omega) le_rfl)
    (by linarith [d.upper,width N]) hl

end Landing

end Erdos195.Reef
