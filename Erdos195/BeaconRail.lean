import Erdos195.BeaconCadence

/-!
# A relay through successively finer meshes

At each step we preserve all shallower bits. The two candidate offsets
both flip the current bit; exactly one sets up the next advance.
-/

namespace Erdos195.Beacon
open Chord

variable {p : Ranking} {x y d H C T : ℤ}

structure Walk (H x y t : ℤ) : Prop where
  inside : min x y ≤ t
  width : |t-x| ≤ 2*H
  gain : |y-t|+H ≤ |y-x|

private theorem offsets (hd : 0 < d) (hh : 5*d ≤ H) (hg : 2*H < |y-x|) :
    ∃ u v, u%2 = 1 ∧ v%2 = 1 ∧ Walk H x y (x+d*u) ∧ Walk H x y (x+d*v) ∧
      (v=u+2 ∨ v=u-2) := by
  let k := H/(2*d)
  have he : 2*d*k ≤ H := by rw [mul_comm]; exact Int.ediv_mul_le _ (by omega)
  have hu : H < (k+1)*(2*d) :=
    (Int.ediv_lt_iff_lt_mul (by omega : 0 < 2*d)).mp (by unfold k; omega)
  let a := 2*k+3
  have ha : H ≤ d*a := by unfold a; linarith
  have hb : d*(a+2) ≤ 2*H := by unfold a; linarith
  have he' : d*(a+2)=d*a+2*d := by ring
  have ho : a%2=1 := by unfold a; omega
  rw [abs_eq_max_neg] at hg
  by_cases hx : x < y
  · refine ⟨a,a+2,ho,by omega,?_,?_,.inl rfl⟩ <;> constructor <;>
      (try simp only [abs_eq_max_neg]) <;> omega
  · refine ⟨-a,-(a+2),by omega,by omega,?_,?_,.inr (by omega)⟩ <;> constructor <;>
      simp only [abs_eq_max_neg,mul_neg] <;> omega

/-- Move from either endpoint, with the correct temporal orientation
for the finer mesh already at the new point. -/
theorem rail (hp : Function.Injective p) (hd : 0 < d) (he : d%2=0)
    (hh : 5*d ≤ H) (hc : 0 < C) (hg : 2*H < |y-x|)
    (hx : T+2*C*H ≤ x) (hy : T+2*C*H ≤ y)
    (f : Tone p d T C) (g : Tone p (2*d) T C) :
    ∃ t, Walk H x y t ∧ (t-x)%2=0 ∧ (Fast p (2*d) t ↔ Fast p d x) ∧
      (Fast p d x → p x < p t) ∧ (¬Fast p d x → p t < p x) := by
  obtain ⟨u,v,ou,ov,wu,wv,eq⟩ := offsets hd hh hg
  have hc' : 0 ≤ 2*C*H := mul_nonneg (by omega) (by omega)
  have bound {t : ℤ} (w : Walk H x y t) : T+2*C*H ≤ t := (le_min hx hy).trans w.inside
  have toggle : Fast p (2*d) (x+d*v) ↔ ¬Fast p (2*d) (x+d*u) := by
    have hu := bound wu
    have hv := bound wv
    rcases eq with e|e
    · exact g.swap (by omega) (by omega) (z := 1) (by rw [e]; ring) (by decide)
    · exact g.swap (by omega) (by omega) (z := -1) (by rw [e]; ring) (by decide)
  obtain ⟨z,oz,wz,hz⟩ : ∃ z, z%2 = 1 ∧ Walk H x y (x+d*z) ∧
      (Fast p (2*d) (x+d*z) ↔ Fast p d x) := by
    by_cases h : Fast p (2*d) (x+d*u) ↔ Fast p d x
    · exact ⟨u,ou,wu,h⟩
    · exact ⟨v,ov,wv,by tauto⟩
  have h₀ : (x+d*z-x)%2 = 0 := by
    rw [add_sub_cancel_left,Int.mul_emod,he]
    simp
  have t := bound wz
  have bw := mul_le_mul_of_nonneg_left wz.width hc.le
  rw [show C*(2*H)=2*C*H by ring] at bw
  have h := f.chord x (x+d*z) z (by omega) (by omega) rfl oz
  have ne : x ≠ x+d*z := by
    intro e
    have := wz.gain
    rw [← e] at this
    omega
  exact ⟨x+d*z,wz,h₀,hz,h.mpr,fun k =>
    lt_of_le_of_ne (le_of_not_gt (mt h.mp k)) (hp.ne ne).symm⟩

end Erdos195.Beacon
