import Erdos195.RadixRank

/-! # The short-step alternative: no more than one shell boundary -/

namespace Erdos195.Radix.Data.Valid
open Mantissa

variable {D : Data} (v : D.Valid)

include v in
theorem flip_digit (n : ℕ) {x y z h : ℤ} (hy : y = x+h) (hz : z = y+h)
    (hu : h%D.L ≠ 0) : D.digit n x < D.digit n y ↔ D.digit n z < D.digit n y := by
  have he : z = x+2*h := by omega
  have hf := v.flip x h hu
  rw [← hy, ← he] at hf
  have hn : D.lane x ≠ D.lane y := by
    intro hh
    have hh' := (v.congr _ _).mp hh.symm
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show y-x = h by omega] at hh'
    contradiction
  have hn' : D.lane z ≠ D.lane y := by
    intro hh
    have hh' := (v.congr _ _).mp hh
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show z-y = h by omega] at hh'
    contradiction
  have ha := v.range x
  have hb := v.range y
  have hc := v.range z
  unfold digit; split <;> omega

include v in
theorem reverse_digit (n : ℕ) (x y : ℤ) :
    D.digit (n+1) x < D.digit (n+1) y ↔ D.digit n y < D.digit n x := by
  have ha := v.range x
  have hb := v.range y
  unfold digit; split_ifs <;> omega

private theorem apart {x y h : ℤ} (hy : y = x+h) (hu : h%D.L ≠ 0) :
    x%D.L ≠ y%D.L := by
  intro he
  have hh := he.symm
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show y-x = h by omega] at hh
  contradiction

theorem no_three {a b c h : ℤ} {n : ℕ}
    (hb : b = a+h) (hc : c = b+h) (hu : h%D.L ≠ 0)
    (ha' : D.Shell (n+1) a) (hb' : D.Shell (n+1) b) (hc' : D.Shell (n+1) c)
    (hab : v.rank a < v.rank b) (hbc : v.rank b < v.rank c) : False := by
  have h₁ := (v.lane_iff ha' hb' (apart hb hu)).mp hab
  have h₂ := (v.lane_iff hb' hc' (apart hc hu)).mp hbc
  exact lt_asymm h₂ ((v.flip_digit n hb hc hu).mp h₁)

theorem no_split {a b c d h : ℤ} {n : ℕ}
    (hb : b = a+h) (hc : c = b+h) (hd : d = c+h) (hu : h%D.L ≠ 0)
    (ha' : D.Shell (n+1) a) (hb' : D.Shell (n+1) b)
    (hc' : D.Shell (n+2) c) (hd' : D.Shell (n+2) d)
    (hab : v.rank a < v.rank b) (hcd : v.rank c < v.rank d) : False := by
  have h₁ := (v.lane_iff ha' hb' (apart hb hu)).mp hab
  have h₂ := (v.lane_iff hc' hd' (apart hd hu)).mp hcd
  have h₃ := (v.flip_digit n hb hc hu).mp h₁
  have h₄ := (v.flip_digit n hc hd hu).mpr ((v.reverse_digit n _ _).mp h₂)
  exact lt_asymm h₃ h₄

def Small (D : Data) (h : ℤ) := 3*h.natAbs ≤ D.radius 2 - D.radius 1

include v in
theorem advance {a d h : ℤ} (n : ℕ) (ha : mag a < D.radius (n+1))
    (hd : d = a+3*h) (hs : Small D h) : mag d < D.radius (n+2) := by
  have hh : mag d ≤ mag a + 3*h.natAbs := by
    unfold mag; split_ifs <;> omega
  have he (k : ℕ) : D.radius k * (D.L-1) = D.radius (k+1) - D.radius k := by
    rw [Nat.mul_sub, mul_one, radius_succ]
  have hl := Nat.mul_le_mul_right (D.L-1) (v.rad_mono.monotone (show 1 ≤ n+1 by omega))
  rw [he 1, he (n+1)] at hl
  change D.radius 2 - D.radius 1 ≤ D.radius (n+2) - D.radius (n+1) at hl
  have hp := v.rad_mono (show n+1 < n+2 by omega)
  unfold Small at hs
  omega

theorem forbid_small {a b c d h : ℤ} (hb : b = a+h) (hc : c = b+h) (hd : d = c+h)
    (hu : h%D.L ≠ 0) (hs : Small D h) (ho : D.radius 1 ≤ mag b)
    (hab : v.rank a < v.rank b) (hbc : v.rank b < v.rank c) (hcd : v.rank c < v.rank d) :
    False := by
  obtain ⟨n, hb'⟩ := v.outer ho
  obtain ⟨hl, hh⟩ := v.bounds hb'
  by_cases ha : mag a < D.radius (n+1)
  · have ht := (v.cut (n+1+1) d).mpr (v.advance n ha (show d = a+3*h by omega) hs)
    exact v.no_three hc hd hu hb' (v.shell_rank.mpr (by omega)) (v.shell_rank.mpr (by omega))
      hbc hcd
  have ha' : D.Shell (n+1) a := ⟨not_lt.mp ha, (v.cut _ _).mp (hab.trans hh)⟩
  by_cases ht' : v.rank c < D.limit (n+1+1)
  · exact v.no_three hb hc hu ha' hb' (v.shell_rank.mpr (by omega)) hab hbc
  have ht := (v.cut (n+2+1) d).mpr (v.advance (n+1) ha'.2 (by omega) hs)
  change ¬ v.rank c < D.limit (n+2) at ht'
  exact v.no_split hb hc hd hu ha' hb' (v.shell_rank.mpr (by omega))
    (v.shell_rank.mpr (by omega)) hab hcd

end Erdos195.Radix.Data.Valid
