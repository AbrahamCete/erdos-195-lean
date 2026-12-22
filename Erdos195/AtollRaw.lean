import Erdos195.AtollTicket

/-! # The guide can be arbitrarily thin with no change in the odd alphabet -/

namespace Erdos195.Atoll
open Reef Branch Beacon Chord Tide

variable {N : ℕ} {a : Guide N} {p : Ranking} {W : ℤ}

private def rate (N : ℕ) (W : ℤ) := 2^33*room N + 2*W + 100

private theorem base (N : ℕ) : 10^26 ≤ 2^33*room N := by linarith [rich N]

theorem Quiet.account (ha : Flexible a) (h : Quiet p a W) (hW : 0 ≤ W) :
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
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (by unfold rate;have := base N;omega)
  obtain ⟨D,hD,hs,hc⟩ := Reef.reserve (base N) hW (v := v) hh
  rw [me,be] at hD
  have eq : v.q p = zoom p k r := by
    funext j;unfold Beam.q Beam.u zoom;rw [me];exact congrArg p (add_comm _ _)
  refine ⟨D,hD,?_⟩
  rw [←eq]
  refine ticket ha h rfl ht (fun i hi => ?_) hc
  exact ⟨(hs i hi).1,by rw [mul_assoc];exact (hs i hi).2⟩

theorem clash (ha : Flexible a) (h : Quiet p a W) (g : Quiet (rev p) a.rev W)
    (hW : 0 ≤ W) : False :=
  overrun a (by unfold rate;have := base N;omega) (h.account ha hW) (g.account ha.rev hW)

private theorem positive (a : Guide N) (hp : Function.Injective p) (h4 : FourFree p)
    (h : ¬Quiet p a W) :
    ∃ (j : ℕ) (x z : ℤ), 0 < z ∧ z ≤ colors ∧ z%2 = 1 ∧ a.cost j x ≤ credit N ∧
      W ≤ x ∧ 2^N*(z*2^j) ≤ x ∧ Desc p x (z*2^j) := by
  by_contra! h'
  exact h ⟨hp,h4,h'⟩

theorem turn (ha : Flexible a) (hp : Function.Injective p) (h4 : FourFree p) (hW : 0 ≤ W) :
    ∃ (j : ℕ) (x z : ℤ), |z| ≤ colors ∧ z%2=1 ∧ a.cost j x ≤ credit N ∧
      W ≤ |x| ∧ 0 < x*z ∧ 2^N*|z*2^j| ≤ |x| ∧ Desc p x (z*2^j) := by
  by_cases he : Quiet p a W
  · obtain ⟨j,x,z,hz,hu,ho,hc,hw,hl,hr⟩ :=
      positive a.rev (rev_inj hp) (Surge.reverse_free h4) (fun hw => clash ha he hw hW)
    have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
    refine ⟨j,-x,-z,by rwa [abs_neg,abs_of_pos hz],by omega,hc,by rwa [abs_neg,abs_of_pos hx],
      by rw [neg_mul_neg];exact mul_pos hx hz,?_,?_⟩
    · rwa [neg_mul,abs_neg,abs_of_pos (by positivity : 0 < z*2^j),abs_neg,abs_of_pos hx]
    simpa only [Desc,rev,neg_mul,mul_neg,neg_add] using hr
  obtain ⟨j,x,z,hz,hu,ho,hc,hw,hl,hr⟩ := positive a hp h4 he
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
  exact ⟨j,x,z,by rwa [abs_of_pos hz],ho,hc,by rwa [abs_of_pos hx],mul_pos hx hz,
    by rwa [abs_of_pos (by positivity : 0 < z*2^j),abs_of_pos hx],hr⟩

end Erdos195.Atoll
