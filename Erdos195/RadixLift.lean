import Erdos195.RadixOuter
import Erdos195.MantissaSpectrum

/-!
# Lifting a finite seam to all dyadic multiples

Only progressions whose *first two* terms are in the base are tested.
The test uses the first outer shell and a single sentinel for later ranks.
All other progressions either meet at most two consecutive outer shells
at small steps, or project to a strictly smaller exponent.
-/

namespace Erdos195.Radix.Data
open Mantissa

def probe (D : Data) (x : ℤ) :=
  if mag x < D.radius 1 then D.base x
  else if mag x < D.radius 2 then D.base (x/D.L) + D.gap 0 * (D.lane x + 1)
  else D.limit 2

def Seam (D : Data) (q : ℤ) : Prop :=
  ∀ (k : ℕ) (a : ℤ), mag a < D.radius 1 → mag (a+q*2^k) < D.radius 1 →
    ¬Walk D.probe a (q*2^k)

namespace Valid

variable {D : Data} (v : D.Valid)

theorem probe_eq (x : ℤ) : D.probe x = min (v.rank x) (D.limit 2) := by
  by_cases hx : mag x < D.radius 2
  · rw [min_eq_left ((v.cut _ _).mpr hx).le]
    unfold probe
    split
    · exact (v.base_eq (by assumption)).symm
    · rw [v.recurrence (show D.Shell (0+1) x from
        ⟨not_lt.mp (by assumption), hx⟩),
        v.base_eq ((v.mag_lt_div x 1).mpr hx), digit]
      rfl
  · have hh := v.rad_mono (by decide : 1 < 2)
    rw [min_eq_right (not_lt.mp (mt (v.cut _ _).mp hx)), probe, ite_eq_right (by omega),
      ite_eq_right hx]

theorem seam_test {q : ℤ} (hm : D.Seam q) (k : ℕ) (x : ℤ)
    (hx : mag x < D.radius 1) (hy : mag (x+q*2^k) < D.radius 1) :
    ¬Walk v.rank x (q*2^k) := by
  intro hw
  have hc : mag (x+2*(q*2^k)) < D.radius 2 := by
    have hu : 4*D.radius 1 ≤ D.radius 2 := by
      rw [show (2:ℕ) = 1+1 by rfl, radius_succ _ 1, mul_comm 4]
      exact Nat.mul_le_mul_left _ v.radix
    unfold mag at *
    split_ifs at * <;> omega
  have hr := (v.cut _ _).mpr hc
  apply hm k x hx hy
  unfold Walk at *
  simp only [v.probe_eq]
  omega

theorem down_first {a b : ℤ} (ha : v.rank a < v.rank b) (hb : D.radius 1 ≤ mag b)
    (he : a%D.L = b%D.L) : v.rank (a/D.L) < v.rank (b/D.L) := by
  by_cases hl : D.radius 1 ≤ mag a
  · exact (v.down hl hb he).mp ha
  have hc (z : ℤ) : v.rank (z/D.L) < D.limit 0 ↔ mag z < D.radius 1 :=
    (v.cut 0 _).trans (v.mag_lt_div _ _)
  exact lt_of_lt_of_le ((hc a).mpr (by omega)) (not_lt.mp (mt (hc b).mp (not_lt.mpr hb)))

theorem descend (a t : ℤ) (ho : D.radius 1 ≤ mag (a+t*D.L))
    (hw : Walk v.rank a (t*D.L)) : Walk v.rank (a/D.L) t := by
  let b := a+t*D.L
  let c := a+2*(t*D.L)
  let d := a+3*(t*D.L)
  obtain ⟨hab, hbc, hcd⟩ := hw
  have hh : ¬ v.rank b < D.limit 1 := mt (v.cut _ _).mp (not_lt.mpr ho)
  have hc : D.radius 1 ≤ mag c :=
    not_lt.mp (mt (v.cut _ _).mpr (not_lt.mpr ((not_lt.mp hh).trans hbc.le)))
  have hd : D.radius 1 ≤ mag d :=
    not_lt.mp (mt (v.cut _ _).mpr (not_lt.mpr ((not_lt.mp hh).trans (hbc.trans hcd).le)))
  have hr (m : ℤ) : (a + m*(t*D.L)) % D.L = a % D.L := by
    rw [← mul_assoc, Int.add_mul_emod_self_right]
  have hb : b%D.L = a%D.L := Int.add_mul_emod_self_right _ _ _
  have h₁ := v.down_first hab ho hb.symm
  have h₂ := (v.down ho hc (hb.trans (hr 2).symm)).mp hbc
  have h₃ := (v.down hc hd ((hr 2).trans (hr 3).symm)).mp hcd
  have hv (m : ℤ) : (a + m*(t*D.L))/D.L = a/D.L + m*t := by
    rw [← mul_assoc, Int.add_mul_ediv_right _ _ v.posInt.ne']
  change v.rank (a/D.L) < v.rank (b/D.L) at h₁
  have hu : b/D.L = a/D.L + t := Int.add_mul_ediv_right _ _ v.posInt.ne'
  rw [hu] at h₁
  unfold c d at h₃
  unfold c at h₂
  rw [hu, hv] at h₂
  rw [hv, hv] at h₃
  exact ⟨h₁, h₂, h₃⟩

/-- A finite certificate at every exponent below the radix, and a
finite two-old seam, exclude the *entire* dyadic orbit of a signed q. -/
theorem lift {q : ℤ} {e : ℕ} (he : 0 < e) (hL : (D.L:ℤ) = 2^e)
    (low : ∀ k : ℕ, k < e → (q*2^k)%D.L ≠ 0 ∧ Small D (q*2^k))
    (hs : D.Seam q) (k : ℕ) (a : ℤ) : ¬Walk v.rank a (q*2^k) := by
  intro hw
  by_cases ho : mag (a+q*2^k) < D.radius 1
  · have ha := (v.cut _ a).mp (hw.1.trans ((v.cut _ _).mpr ho))
    exact v.seam_test hs k a ha ho hw
  by_cases hk : k < e
  · obtain ⟨hu, ht⟩ := low k hk
    exact v.forbid_small (a := a) (b := a+q*2^k) (c := a+2*(q*2^k)) (d := a+3*(q*2^k))
      rfl (by omega) (by omega) hu ht (not_lt.mp ho) hw.1 hw.2.1 hw.2.2
  have hx : q*2^k = q*2^(k-e)*D.L := by
    rw [hL, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hx] at ho hw
  exact lift he hL low hs (k-e) (a/D.L) (v.descend _ _ (not_lt.mp ho) hw)
termination_by k

end Valid
end Erdos195.Radix.Data
