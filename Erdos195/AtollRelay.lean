import Erdos195.AtollPlace
import Erdos195.AtollCarpet

/-! # Guided relays with an absolute odd alphabet -/

namespace Erdos195.Atoll
open Reef Direction Flare

variable {N : ℕ} {a : Guide N} {v : Beam a} {p : Ranking} {x y W H f r : ℤ}

private theorem under (d : Landing v x f r) (hs : Safe v W x)
    (hc : v.mesh*d.q*room N ≤ v.u x) {i : ℤ} (hi : 0 ≤ i) : Safe d.w W i := by
  have h₀ := mul_nonneg (by have := d.pos;omega : 0 ≤ d.q) hi
  have hh : v.u x ≤ d.w.u i := by
    rw [d.atPoint];exact v.mono (by have := d.left;omega)
  exact ⟨hs.1.trans hh,by rw [d.scale];exact hc.trans hh⟩

theorem bridge (d : Landing v x f r) (h : Quiet p a W) (hs : Safe v W x)
    (hc : v.Close x y) (hu : v.mesh*d.q*room N ≤ v.u x)
    (hh : 5*d.q ≤ H) (hl : x+4*H < y)
    (left : ∀ b, x < b → b ≤ x+2*H → f ∣ b-r → v.q p x < v.q p b)
    (right : ∀ b, y-2*H ≤ b → b < y → f ∣ b-r → v.q p b < v.q p y)
    (move : ∀ i j, Safe d.w W i → d.w.Close i j → i < j → j-i < y-x → i%2 ≠ j%2 →
      d.w.q p i < d.w.q p (i+1) → d.w.q p (j-2) < d.w.q p j → d.w.q p i < d.w.q p j) :
    v.q p x < v.q p y := by
  obtain ⟨i,j,hi,hij,hp,ha,hb,ht,h₁,h₂⟩ :=
    d.passage (h.short (under d hs hu le_rfl)).band hh hl
  have he := move i j (under d hs hu hi) (d.inside hc hi ht.le) hij (d.shorter hi hij ht.le)
    hp h₁ h₂
  unfold Beam.q at he
  rw [d.atPoint,d.atPoint] at he
  have hx : x < d.b+d.q*i :=
    d.left.trans_le (le_add_of_nonneg_right (mul_nonneg (by have := d.pos;omega) hi))
  exact lt_trans (left _ hx ha (d.residue i)) (lt_trans he (right _ hb ht (d.residue j)))

/-- The gap ceases to be passed to finer grids well before the physical
mesh becomes unaffordable. The final comparison uses Rill. -/
theorem relay {v : Beam a} {x y : ℤ} (ha : Flexible a) (h : Quiet p a W)
    (hv : Active v) (hs : Safe v W x) (hc : v.Close x y)
    (hxy : x < y) (hp : x%2 ≠ y%2)
    (hr : v.q p x < v.q p (x+1)) (hw : v.q p (y-2) < v.q p y) :
    v.q p x < v.q p y := by
  by_cases hy : y-x ≤ far N
  · exact (h.short hs).arrive le_rfl hxy hy hp (by decide : (0:ℤ) < 2)
      (by decide) (by decide) hr hw
  have hd := distant N
  have he : x+4*strip N < y := by
    have hh : 4*strip N ≤ 20*ratio N := by
      unfold strip ratio;rw [pow_add]
      have : (0:ℤ) < 2^N := by positivity
      omega
    omega
  obtain ⟨r,h₁,h₂⟩ := carpet (h.well hs) he hp hr hw
  obtain ⟨d,hq,hw'⟩ := place ha v hv x r
  have hl : x+4*(5*d.q)<y := by linarith [d.upper]
  have hu : v.mesh*d.q*room N ≤ v.u x := by
    have hh := mul_le_mul_of_nonneg_left d.upper (by have := rich N;omega : 0 ≤ room N)
    have hv' : 32*(d.q*room N) ≤ y-x := by linarith [safe N]
    have := mul_le_mul_of_nonneg_left hv' v.mesh_pos.le
    have h₃ := hc
    unfold Beam.Close at h₃
    rw [v.sub] at h₃
    linarith
  exact bridge d h hs hc hu le_rfl hl
    (fun _ hx hu => h₁ _ hx (by omega)) (fun _ hx hu => h₂ _ (by omega) hu)
    (fun _ _ h₁ h₂ h₃ _ h₅ h₆ h₇ => relay ha h hw' h₁ h₂ h₃ h₅ h₆ h₇)
termination_by (y-x).toNat
decreasing_by omega

end Erdos195.Atoll
