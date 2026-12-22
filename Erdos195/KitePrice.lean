import Erdos195.KiteReach

/-! # One affordable power shared by both fronts -/

namespace Erdos195.Kite

/-- The same drift E and power P will be used at two (possibly
different) positions between 9D and 10SD. -/
structure Price (S T D G E P : ℤ) : Prop where
  size : 10 ≤ S
  base : 30 ≤ T
  cap : G ≤ D
  large : T ≤ E
  fee : 10000*S*E ≤ G
  pow : ∃ j : ℕ, P = 3^j
  pos : 3 ≤ P
  low : 100*E*P ≤ D
  high : D ≤ 300*E*P

variable {S T D G E P : ℤ}

theorem Price.choose (s : 10 ≤ S) (t : 30 ≤ T) (g : G ≤ D)
    (e : T ≤ E) (v : 10000*S*E ≤ G) :
    ∃ P, Price S T D G E P := by
  have a : 0 < E := by omega
  have b : 0 < 100*E := by omega
  have c : 100000*E ≤ D := by nlinarith
  have f : 1 ≤ D/(100*E) := (Int.le_ediv_iff_mul_le b).mpr (by omega)
  obtain ⟨j,l,u⟩ := exists_nat_pow_near f (show (1:ℤ) < 3 by decide)
  rw [pow_succ] at u
  have L := (Int.le_ediv_iff_mul_le b).mp l
  have U := (Int.ediv_lt_iff_lt_mul b).mp u
  refine ⟨3^j,s,t,g,e,v,⟨j,rfl⟩,?_,?_,?_⟩
  · by_contra! h
    nlinarith only [c,U,mul_le_mul_of_nonneg_right (show (3:ℤ)^j ≤ 2 by omega) a.le,a]
  · nlinarith only [L]
  · nlinarith only [U]

theorem Price.limit (p : Price S T D G E P) :
    E ≤ 1000*S*E ∧ 3*(1000*S*E)+2 ≤ G ∧ 1000*S*E ≤ D := by
  have a := p.large
  have b := p.base
  have c := p.size
  have d := p.fee
  have h := p.cap
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem Price.funds (p : Price S T D G E P) : 1 ≤ D ∧ 0 < E := by
  have := p.limit
  have := p.large
  have := p.base
  omega

end Erdos195.Kite
