import Erdos195.RippleLattice
import Mathlib.NumberTheory.Multiplicity

/-!
# An affine rotation on the frequencies missed by pure multiplication

A small period for multiplication need not be a small period for an
affine map.  On the chosen progression all primes in such a frequency
divide the multiplier minus one, and none divides the translation.
Lifting the exponent detects a genuine phase change.
-/

namespace Erdos195.Spiral
open Finset
noncomputable section

def wind (D t : ℕ) := ∑ j ∈ range t, D^j

variable {D t R : ℕ}

theorem wind_mul (hd : 1 < D) (t : ℕ) :
    wind D t * (D-1) = D^t-1 := geom_sum_mul_of_one_le hd.le t

theorem wind_dvd (hd : 1 < D) (ht : 0 < t)
    (h : ∀ q : ℕ, q.Prime → q ∣ R → Odd q ∧ q ∣ D-1)
    (hw : R ∣ wind D t) : R ∣ t := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd t R).mpr
  intro q k hq hv
  by_cases hk : k = 0
  · simp [hk]
  have hqr : q ∣ R := dvd_trans (dvd_pow_self _ hk) hv
  obtain ⟨o,dm⟩ := h q hq hqr
  have nd : ¬q ∣ D := by
    intro e
    have H := Nat.dvd_sub e dm
    rw [Nat.sub_sub_self hd.le] at H
    exact hq.not_dvd_one H
  let _ : Fact q.Prime := ⟨hq⟩
  have e : wind D t ≠ 0 := by
    intro he
    have b := wind_mul hd t
    rw [he,zero_mul] at b
    exact (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow ht.ne' hd)) b.symm
  have w := padicValNat.pow_sub_pow o hd dm nd ht.ne'
  rw [one_pow,← wind_mul hd t,padicValNat.mul e (Nat.sub_ne_zero_of_lt hd)] at w
  have b := (padicValNat_dvd_iff_le e).mp (dvd_trans hv hw)
  exact (padicValNat_dvd_iff_le ht.ne').mpr (by omega)

theorem wind_moves (hd : 1 < D) (hr : 1 < R) (c : ℕ)
    (h : ∀ q : ℕ, q.Prime → q ∣ R → Odd q ∧ q ∣ D-1 ∧ ¬ q ∣ c) :
    ¬ R ∣ c * wind D R.totient := by
  intro w
  have co : R.Coprime c := Nat.coprime_of_dvd fun q pr e => (h q pr e).2.2
  have t := Nat.totient_pos.mpr (by omega : 0 < R)
  have f := wind_dvd hd t (fun q pr e => ⟨(h q pr e).1,(h q pr e).2.1⟩)
    (co.dvd_of_dvd_mul_left w)
  exact not_lt_of_ge (Nat.le_of_dvd t f) (Nat.totient_lt R hr)

end
end Erdos195.Spiral
