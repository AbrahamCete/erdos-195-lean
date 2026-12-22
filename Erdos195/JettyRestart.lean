import Erdos195.JettyTurn
import Erdos195.ReefFixed

/-! # The thin-column obstruction restarts at every aligned prefix -/

namespace Erdos195.Jetty
open Swell Tide

variable {a : Reef.Guide 40} {p : Ranking} {x r d u z : ℤ} {L T j k : ℕ}

theorem restart (ha : Rich a) (hp : Function.Injective p) (h4 : FourFree p)
    (r d : ℤ) (hd : 0 < d) (hk : 40 ∣ k) (u : ℤ) (L T : ℕ) :
    ∃ (j : ℕ) (y z : ℤ), k ≤ j ∧ (2:ℤ)^k ∣ y-u ∧ |z| ≤ 2^700 ∧ z%2=1 ∧
      a.cost j y ≤ a.cost k u + credit ∧ Shoal.wakes p gear r d z L T j y := by
  let c := r+d*u
  let f := d*2^k
  have hf : 0 < f := by unfold f;positivity
  obtain ⟨B,hB⟩ := radius hp T
  obtain ⟨E,hE⟩ := gentle.2 k
  obtain ⟨i,x,z,hz,ho,hc,hy,hu,hr⟩ := turn (ha.shifted hk u odd_one)
    (affine_inj hp c hf.ne') (affine_fourFree h4 c f) (L*E+c.natAbs+B+1)
  obtain ⟨hs,hx,hb⟩ := Shoal.normalize_turn (L := L*E) (r := c) (M := B) gentle hf hy hu
  refine ⟨k+i,u+2^k*x,z,by omega,⟨x,by ring⟩,hz,ho,?_,?_⟩
  · simp only [shift,mul_one] at hc
    omega
  unfold Shoal.wakes
  rw [show r+d*(u+2^k*x)=c+f*x by unfold c f;ring,
    show d*(z*2^(k+i))=f*(z*2^i) by unfold f;rw [pow_add];ring]
  refine ⟨hs,le_trans ?_ hx,hB _ hb,by unfold Desc at hr ⊢;ring_nf at hr ⊢;exact hr⟩
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact_mod_cast (show L*gear (k+i) ≤ L*E*gear i by
    rw [add_comm k, mul_assoc]
    exact Nat.mul_le_mul_left _ (hE i))

private theorem wider {C : ℤ} (hz : |z| ≤ C) (L : ℕ) (d : ℤ) :
    wide L d z ≤ wide L d C := by
  unfold wide
  have hh : z.natAbs ≤ C.natAbs := by
    exact_mod_cast (show (z.natAbs:ℤ) ≤ C.natAbs by
      rw [Int.natCast_natAbs,Int.natCast_natAbs]
      exact hz.trans (le_abs_self _))
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)) _) _)

/-- The strict height test, with a prescribed alignment rather than a
mere positive measure lower bound. -/
theorem launch (ha : Rich a) (hp : Function.Injective p) (h4 : FourFree p)
    (r d : ℤ) (hd : 0 < d) (hk : 40 ∣ k) (u : ℤ) (L T : ℕ) :
    ∃ (j : ℕ) (y z : ℤ), k ≤ j ∧ (2:ℤ)^k ∣ y-u ∧ |z| ≤ 2^700 ∧ z%2=1 ∧
      a.cost j y ≤ a.cost k u + credit ∧ swath p r d z L T j y := by
  obtain ⟨j,y,z,hj,he,hz,ho,hc,hx,hg,ht,hr⟩ := restart ha hp h4 r d hd hk u
    (wide L d (2^700)) T
  have hl : (wide L d z:ℤ) ≤ wide L d (2^700) := Nat.cast_le.mpr (wider hz L d)
  exact ⟨j,y,z,hj,he,hz,ho,hc,hx,narrow hd ho (le_trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (Int.natCast_nonneg (gear j)))
        (abs_nonneg (d*(z*2^j)))) hg),ht,hr⟩

theorem weaken {L' T' : ℕ} (h : swath p r d z L T j x)
    (hl : L' ≤ L) (ht : T' ≤ T) : swath p r d z L' T' j x :=
  ⟨h.1,h.2.1.weaken (by positivity) (by gcongr) (abs_nonneg _) le_rfl,
    ht.trans h.2.2.1,h.2.2.2⟩

end Erdos195.Jetty
