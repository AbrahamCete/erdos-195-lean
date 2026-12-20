import Erdos195.RadixFour
import Erdos195.RadixEight
import Erdos195.RadixLong
import Erdos195.CutBands

/-! # Exact matching and extended dyadic exclusions -/

namespace Erdos195
open Mantissa

namespace Radix

abbrev Packet.Early (P : Packet) (r : ℕ) :=
  ∀ i : Fin (2*P.data.radius 1), let x := (i.val:ℤ) - P.data.radius 1;
    P.data.base x < 2*r ↔ mag x < r

theorem Packet.first {P : Packet} (v : P.data.Valid) {r : ℕ}
    (hr : r ≤ P.data.radius 1) (he : P.Early r) (x : ℤ) :
    v.rank x < 2*r ↔ mag x < r := by
  by_cases hx : mag x < P.data.radius 1
  · rw [v.base_eq hx]
    have hn := mag_lt.mp hx
    have hh := he ⟨(x + P.data.radius 1).toNat, by omega⟩
    dsimp only at hh
    rwa [show (((x + P.data.radius 1).toNat:ℕ):ℤ) - P.data.radius 1 = x by omega] at hh
  · have hh := mt (v.cut 1 x).mp hx
    unfold Data.limit at hh
    omega

theorem Four.cuts : Cuts Four.ok.enum.symm := by
  intro n x
  have hh : Four.ok.rank x < 2*4^n ↔ mag x < 4^n := by
    match n with
    | 0 => exact Packet.first Four.ok (by decide) (by decide +kernel) x
    | 1 => exact Packet.first Four.ok (by decide) (by decide +kernel) x
    | n+2 =>
      have he : Four.seed.data.radius n = 4^(n+2) := by
        change 16*4^n = 4^(n+2)
        rw [pow_add, mul_comm]; rfl
      have ht := Four.ok.cut n x
      rwa [Data.limit, he] at ht
  change Four.ok.rank x < _ ↔ _
  rw [hh, mag_lt]; push_cast; rfl

theorem Eight.cuts (n : ℕ) (x : ℤ) :
    Eight.ok.enum.symm x < 2*8^n ↔ -(8^n) ≤ x ∧ x < 8^n := by
  have hh : Eight.ok.rank x < 2*8^n ↔ mag x < 8^n := by
    match n with
    | 0 => exact Packet.first Eight.ok (by decide) (by decide +kernel) x
    | n+1 =>
      have he : Eight.seed.data.radius n = 8^(n+1) := by
        change 8*8^n = 8^(n+1)
        rw [pow_succ']
      have ht := Eight.ok.cut n x
      rwa [Data.limit, he] at ht
  change Eight.ok.rank x < _ ↔ _
  rw [hh, mag_lt]; push_cast; rfl

theorem Long.cuts (n : ℕ) (x : ℤ) :
    Long.ok.enum.symm x < 2*(16*8^n) ↔ -(16*8^n) ≤ x ∧ x < 16*8^n := by
  have ht := Long.ok.cut n x
  change Long.ok.rank x < 2*(16*8^n) ↔ mag x < 16*8^n at ht
  rw [mag_lt] at ht
  push_cast at ht
  exact ht

end Radix

open Radix

/-- Under exact cuts at the powers of four, three initial odd-part orbits
can be omitted simultaneously. The fourth cannot be omitted even alone. -/
theorem power_four_optimal :
    (∃ f : ℕ ≃ ℤ, f 0 = 0 ∧ Cuts f.symm ∧
      Orbit f.symm 1 ∧ Orbit f.symm 3 ∧ Orbit f.symm 5) ∧
    ∀ p : Ranking, Function.Injective p → Cuts p → ¬Orbit p 7 := by
  refine ⟨⟨Four.ok.enum, Four.origin, Four.cuts, Four.orbit1, Four.orbit3, Four.orbit5⟩, ?_⟩
  intro p hi hc h
  obtain ⟨x, d, hd, hw⟩ := forced_seven hi hc 0
  have hh : d = 7 ∨ d = -7 := by omega
  rcases hh with rfl | rfl
  · exact (h 0 x).1 (by simpa using hw)
  · exact (h 0 x).2 (by simpa using hw)

theorem power_eight_exclusion :
    ∃ f : ℕ ≃ ℤ, f 0 = 0 ∧
      (∀ n : ℕ, ∀ x : ℤ, f.symm x < 2*8^n ↔ -(8^n) ≤ x ∧ x < 8^n) ∧
      Orbit f.symm 1 ∧ Orbit f.symm 3 ∧ Orbit f.symm 5 ∧ Orbit f.symm 7 :=
  ⟨Eight.ok.enum, Eight.origin, Eight.cuts, Eight.orbit1, Eight.orbit3,
    Eight.orbit5, Eight.orbit7⟩

/-- A single permutation of all integers avoids every signed four-term
progression with odd part of its step at most nine. -/
theorem nine_exclusion :
    ∃ f : ℕ ≃ ℤ, f 0 = 0 ∧
      (∀ n : ℕ, ∀ x : ℤ, f.symm x < 2*(16*8^n) ↔ -(16*8^n) ≤ x ∧ x < 16*8^n) ∧
      Orbit f.symm 1 ∧ Orbit f.symm 3 ∧ Orbit f.symm 5 ∧ Orbit f.symm 7 ∧ Orbit f.symm 9 :=
  ⟨Long.ok.enum, Long.origin, Long.cuts, Long.orbit1, Long.orbit3,
    Long.orbit5, Long.orbit7, Long.orbit9⟩

end Erdos195
