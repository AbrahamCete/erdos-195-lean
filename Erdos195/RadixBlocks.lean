import Erdos195.RadixBarrier

/-! # A single external witness lifts to solid blocks of starting points -/

namespace Erdos195.Radix
open Mantissa

/-- At each scale there are `L^m` consecutive starts with the same signed
step, which itself grows by the radix at each stage. -/
def Solid (p : Ranking) (L : ℕ) (q : ℤ) := ∃ k : ℕ, ∃ a : ℤ,
  ∀ (m : ℕ) (r : ℤ), 0 ≤ r → r < (L:ℤ)^m →
    Walk p (a*L^m+r) (q*2^k*L^m)

namespace Data

abbrev Test (D : Data) (q : ℤ) (k : ℕ) (a : ℤ) :=
  let h := q*2^k
  D.R ≤ mag (a+h) ∧ D.probe a < D.probe (a+h) ∧ D.probe (a+h) < D.probe (a+2*h) ∧
    D.probe (a+2*h) < D.probe (a+3*h)

namespace Valid

variable {D : Data} (v : D.Valid)

private theorem inner_eq (D : Data) : D.radius 0 = D.R := by simp [radius]

include v in
theorem lift_point {x r : ℤ} (hr : 0 ≤ r) (hu : r < D.L) :
    (x*D.L+r)/D.L = x := by
  rw [add_comm, Int.add_mul_ediv_right _ _ v.posInt.ne', Int.ediv_eq_zero_of_lt hr hu, zero_add]

include v in
theorem lift_outer {x r : ℤ} (hr : 0 ≤ r) (hu : r < D.L) :
    D.radius 1 ≤ mag (x*D.L+r) ↔ D.R ≤ mag x := by
  have hh := v.mag_lt_div (x*D.L+r) 0
  rw [v.lift_point hr hu, inner_eq] at hh
  exact not_lt.symm.trans ((not_congr hh.symm).trans not_lt)

theorem lift_pair {x y r : ℤ} (hr : 0 ≤ r) (hu : r < D.L)
    (hy : D.R ≤ mag y) (h : v.rank x < v.rank y) :
    v.rank (x*D.L+r) < v.rank (y*D.L+r) := by
  have hb := (v.lift_outer hr hu).mpr hy
  by_cases hx : D.R ≤ mag x
  · have he : (x*D.L+r)%D.L = (y*D.L+r)%D.L := by
      rw [add_comm _ r, add_comm _ r, Int.add_mul_emod_self_right, Int.add_mul_emod_self_right]
    apply (v.down ((v.lift_outer hr hu).mpr hx) hb he).mpr
    rwa [v.lift_point hr hu, v.lift_point hr hu]
  · have ha := not_le.mp (mt (v.lift_outer (x := x) hr hu).mp hx)
    exact lt_of_lt_of_le ((v.cut _ _).mpr ha)
      (not_lt.mp (mt (v.cut _ _).mp (not_lt.mpr hb)))

theorem lift_walk {a h r : ℤ} (hr : 0 ≤ r) (hu : r < D.L)
    (ho : D.R ≤ mag (a+h)) (hw : Walk v.rank a h) :
    D.R ≤ mag (a*D.L+r+h*D.L) ∧ Walk v.rank (a*D.L+r) (h*D.L) := by
  have hb : D.radius 0 ≤ mag (a+h) := by rwa [inner_eq]
  have hr₀ := not_lt.mp (mt (v.cut 0 _).mp (not_lt.mpr hb))
  have hc : D.R ≤ mag (a+2*h) := by
    rw [← inner_eq D]
    exact not_lt.mp (mt (v.cut 0 _).mpr (not_lt.mpr (hr₀.trans hw.2.1.le)))
  have hd : D.R ≤ mag (a+3*h) := by
    rw [← inner_eq D]
    exact not_lt.mp (mt (v.cut 0 _).mpr (not_lt.mpr (hr₀.trans (hw.2.1.trans hw.2.2).le)))
  unfold Walk
  rw [show a*D.L+r+h*D.L = (a+h)*D.L+r by ring,
      show a*D.L+r+2*(h*D.L) = (a+2*h)*D.L+r by ring,
      show a*D.L+r+3*(h*D.L) = (a+3*h)*D.L+r by ring]
  have hp := v.rad_mono (by decide : 0 < 1)
  rw [inner_eq] at hp
  exact ⟨hp.le.trans ((v.lift_outer hr hu).mpr ho), v.lift_pair hr hu ho hw.1,
    v.lift_pair hr hu hc hw.2.1, v.lift_pair hr hu hd hw.2.2⟩

theorem iterate {a h : ℤ} (ho : D.R ≤ mag (a+h)) (hw : Walk v.rank a h)
    (m : ℕ) (r : ℤ) (hr : 0 ≤ r) (hu : r < (D.L:ℤ)^m) :
    D.R ≤ mag (a*D.L^m+r+h*D.L^m) ∧ Walk v.rank (a*D.L^m+r) (h*D.L^m) := by
  induction m generalizing r with
  | zero =>
    rw [pow_zero] at hu
    simpa [show r = 0 by omega] using And.intro ho hw
  | succ m ih =>
    rw [pow_succ] at hu ⊢
    obtain ⟨ha, hb⟩ := ih (r/D.L) (Int.ediv_nonneg hr v.posInt.le)
      ((Int.ediv_lt_iff_lt_mul v.posInt).mpr hu)
    have hh := v.lift_walk (Int.emod_nonneg r v.posInt.ne')
      (Int.emod_lt_of_pos r v.posInt) ha hb
    rwa [add_mul, add_assoc _ _ (r % D.L), Int.ediv_mul_add_emod, mul_assoc a, mul_assoc h] at hh

theorem solid_of_hit {q a : ℤ} {k : ℕ} (ht : D.Test q k a) :
    Solid v.rank D.L q := by
  obtain ⟨ho, ht⟩ := ht
  have hw : Walk v.rank a (q*2^k) := by
    simp only [v.probe_eq] at ht
    unfold Walk; omega
  exact ⟨k, a, fun m r hr hu => (v.iterate ho hw m r hr hu).2⟩

theorem solid_of_large (hR : D.L ≤ D.R) {e : ℕ} (he : 0 < e) (hL : D.L = 2^e)
    (q : ℤ) (ho : q%2 = 1) (hq : D.R ≤ q.natAbs) : Solid v.rank D.L q := by
  obtain ⟨k, _, a, _, hh, hw⟩ := v.large hR he hL q ho hq
  exact ⟨k, a, fun m r hr hu => (v.iterate hh hw m r hr hu).2⟩

end Valid
end Data
end Erdos195.Radix
