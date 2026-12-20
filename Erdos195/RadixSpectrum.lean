import Erdos195.RadixBlocks
import Erdos195.RadixExamples

/-! # Exact signed odd-part spectra, with runs of consecutive starts -/

namespace Erdos195
namespace Radix
open Mantissa

def Spectrum (p : Ranking) (L Q : ℕ) :=
  ∀ q : ℤ, q%2 = 1 →
    (q.natAbs ≤ Q → Orbit p q) ∧ (Q < q.natAbs → Solid p L q)

theorem Orbit.neg {p : Ranking} {q : ℤ} (h : Orbit p q) : Orbit p (-q) := by
  intro k x
  rw [neg_neg]
  exact ⟨(h k x).2, (h k x).1⟩

theorem Spectrum.exact {p : Ranking} {L Q : ℕ} (h : Spectrum p L Q) (q : ℤ)
    (ho : q%2 = 1) :
    (∃ (k : ℕ) (x : ℤ), Walk p x (q*2^k)) ↔ Q < q.natAbs := by
  obtain ⟨hl, hh⟩ := h q ho
  constructor
  · rintro ⟨k, x, hx⟩
    exact lt_of_not_ge (fun hu => (hl hu k x).1 hx)
  · intro hu
    obtain ⟨k, x, he⟩ := hh hu
    exact ⟨k, x, by simpa using he 0 0 (by decide) (by simp)⟩

theorem Four.spectrum : Spectrum Four.ok.enum.symm 4 5 := by
  intro q hq
  constructor
  · intro hu
    have hh : q = 1 ∨ q = -1 ∨ q = 3 ∨ q = -3 ∨ q = 5 ∨ q = -5 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Four.orbit1
    · exact Four.orbit1.neg
    · exact Four.orbit3
    · exact Four.orbit3.neg
    · exact Four.orbit5
    · exact Four.orbit5.neg
  · intro hu
    by_cases hh : Four.seed.R ≤ q.natAbs
    · exact Four.ok.solid_of_large (by decide) (e := 2) (by decide) (by decide) q hq hh
    change ¬ 16 ≤ q.natAbs at hh
    have hc : q = -7 ∨ q = 7 ∨ q = -9 ∨ q = 9 ∨ q = -11 ∨ q = 11 ∨ q = -13 ∨ q = 13 ∨ q = -15 ∨ q = 15 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Four.ok.solid_of_hit (k := 3) (a := -1) (by decide +kernel)
    · exact Four.ok.solid_of_hit (k := 0) (a := -53) (by decide +kernel)
    · exact Four.ok.solid_of_hit (k := 0) (a := -16) (by decide +kernel)
    · exact Four.ok.solid_of_hit (k := 0) (a := 13) (by decide +kernel)
    · exact Four.ok.solid_of_hit (k := 0) (a := -14) (by decide +kernel)
    · exact Four.ok.solid_of_hit (k := 0) (a := 39) (by decide +kernel)
    · exact Four.ok.solid_of_hit (k := 0) (a := 55) (by decide +kernel)
    · exact Four.ok.solid_of_hit (k := 1) (a := -4) (by decide +kernel)
    · exact Four.ok.solid_of_hit (k := 0) (a := 61) (by decide +kernel)
    · exact Four.ok.solid_of_hit (k := 0) (a := -62) (by decide +kernel)

theorem Eight.spectrum : Spectrum Eight.ok.enum.symm 8 7 := by
  intro q hq
  constructor
  · intro hu
    have hh : q = 1 ∨ q = -1 ∨ q = 3 ∨ q = -3 ∨ q = 5 ∨ q = -5 ∨ q = 7 ∨ q = -7 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Eight.orbit1
    · exact Eight.orbit1.neg
    · exact Eight.orbit3
    · exact Eight.orbit3.neg
    · exact Eight.orbit5
    · exact Eight.orbit5.neg
    · exact Eight.orbit7
    · exact Eight.orbit7.neg
  · intro hu
    by_cases hh : Eight.seed.R ≤ q.natAbs
    · exact Eight.ok.solid_of_large (by decide) (e := 3) (by decide) (by decide) q hq hh
    change ¬ 8 ≤ q.natAbs at hh
    omega

theorem Long.spectrum : Spectrum Long.ok.enum.symm 8 9 := by
  intro q hq
  constructor
  · intro hu
    have hh : q = 1 ∨ q = -1 ∨ q = 3 ∨ q = -3 ∨ q = 5 ∨ q = -5 ∨ q = 7 ∨ q = -7 ∨ q = 9 ∨ q = -9 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Long.orbit1
    · exact Long.orbit1.neg
    · exact Long.orbit3
    · exact Long.orbit3.neg
    · exact Long.orbit5
    · exact Long.orbit5.neg
    · exact Long.orbit7
    · exact Long.orbit7.neg
    · exact Long.orbit9
    · exact Long.orbit9.neg
  · intro hu
    by_cases hh : Long.seed.R ≤ q.natAbs
    · exact Long.ok.solid_of_large (by decide) (e := 3) (by decide) (by decide) q hq hh
    change ¬ 16 ≤ q.natAbs at hh
    have hc : q = -11 ∨ q = 11 ∨ q = -13 ∨ q = 13 ∨ q = -15 ∨ q = 15 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Long.ok.solid_of_hit (k := 1) (a := -9) (by decide +kernel)
    · exact Long.ok.solid_of_hit (k := 1) (a := 7) (by decide +kernel)
    · exact Long.ok.solid_of_hit (k := 2) (a := 2) (by decide +kernel)
    · exact Long.ok.solid_of_hit (k := 0) (a := -105) (by decide +kernel)
    · exact Long.ok.solid_of_hit (k := 0) (a := -16) (by decide +kernel)
    · exact Long.ok.solid_of_hit (k := 0) (a := 10) (by decide +kernel)

end Radix

open Radix

/-- All five initial dyadic orbits are absent. Every larger odd part
occurs in both signs and with arbitrarily long intervals of consecutive
starts in a single scale progression. -/
theorem radix_spectrum :
    ∃ f : ℕ ≃ ℤ, f 0 = 0 ∧
      (∀ n : ℕ, ∀ x : ℤ, f.symm x < 2*(16*8^n) ↔ -(16*8^n) ≤ x ∧ x < 16*8^n) ∧
      Spectrum f.symm 8 9 :=
  ⟨Long.ok.enum, Long.origin, Long.cuts, Long.spectrum⟩

end Erdos195
