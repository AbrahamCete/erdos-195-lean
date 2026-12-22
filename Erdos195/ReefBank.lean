import Erdos195.ReefTicket

/-! # A comparison on each column of low accrued cost -/

namespace Erdos195.Reef
open Branch Beacon Chord

variable {N : ℕ} {a : Guide N} {v : Beam a} {p : Ranking} {x W : ℤ}

def rate (N : ℕ) (W : ℤ) := room N + 2*W + 100

theorem reserve {C : ℤ} (hr : 10^26 ≤ C) (hW : 0 ≤ W)
    (hx : (C+2*W+100)*v.mesh ≤ v.u x) :
    ∃ D, 6*v.u x ≤ v.mesh*D ∧ (∀ i ≥ x-100, 2*W ≤ v.u i ∧ v.mesh*C ≤ v.u i) ∧
      (∀ i j, x-100 ≤ i → j-i ≤ D → v.Close i j) := by
  let D := 6*(v.u x/v.mesh+1)
  have he := v.mesh_pos
  have hw := le_mul_of_one_le_right hW (show 1 ≤ v.mesh by omega)
  have hm := mul_le_mul_of_nonneg_right hr he.le
  have hu (i : ℤ) (hi : x-100 ≤ i) : v.u x ≤ v.u i + 100*v.mesh := by
    have := mul_le_mul_of_nonneg_left (show x-i ≤ 100 by omega) he.le
    rw [←v.sub] at this;linarith
  refine ⟨D,?_,fun i hi => ?_,fun i j hi hj => ?_⟩
  · have := Int.lt_ediv_add_one_mul_self (v.u x) he
    unfold D;linarith
  · constructor <;> linarith [hu i hi]
  unfold Beam.Close
  rw [v.sub]
  have h := mul_le_mul_of_nonneg_left hj he.le
  unfold D at h
  linarith [hu i hi,Int.ediv_mul_le (v.u x) he.ne']

theorem Quiet.account (h : Quiet p a W) (hW : 0 ≤ W) :
    Shoal.Local p (bill (rate N W)) a.tax := by
  refine ⟨h.inj,h.free,a.nonneg,a.weak,?_⟩
  intro k r x hw hx
  have ht := a.paid k r hw
  let v : Beam a := ⟨k,1,r,by decide,by decide,by decide,by unfold allowance;omega⟩
  have me : v.mesh=2^k := by simp [v,Beam.mesh]
  have be : v.u x=2^k*x+r := by unfold Beam.u;rw [me];exact add_comm _ _
  have hh : rate N W*v.mesh ≤ v.u x := by
    rw [me,be]
    simp only [fee,bill] at hx
    apply le_trans _ hx
    have := room_big N
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (by unfold rate;omega)
  obtain ⟨D,hD,hs,hc⟩ := reserve (room_big N) hW (v := v) hh
  rw [me,be] at hD
  have eq : v.q p = zoom p k r := by
    funext j;unfold Beam.q Beam.u zoom;rw [me];exact congrArg p (add_comm _ _)
  exact ⟨D,hD,by rw [←eq];exact ticket h rfl ht hs hc⟩

theorem clash (h : Quiet p a W) (g : Quiet (rev p) a.rev W) (hW : 0 ≤ W) : False :=
  overrun a (by unfold rate;have := room_big N;omega) (h.account hW) (g.account hW)

end Erdos195.Reef
