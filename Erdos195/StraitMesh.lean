import Erdos195.StraitWindow

/-! # Disjoint step families at a cost of one relative logarithm -/

namespace Erdos195.Strait
open Finset

def rough (D U : ℕ) := window ((Icc 2 U).filter Nat.Prime) D

variable {D U j b d e t : ℕ}

theorem thick (hj : 0 < j) (hb : 10240*(j+1)^3 ≤ 2^b)
    (hD : (2*(2^j))^b ≤ D) : D ≤ 32*(j+1)*#(rough D (2^j)) := by
  apply Table.thick _ hj hb hD
  intro p hp
  obtain ⟨p₀,p₁⟩ := mem_filter.mp hp
  exact ⟨p₁,(mem_Icc.mp p₀).2⟩

theorem many (hj : 0 < j) (hD : 2^((j+1)*(3*j+14)) ≤ D) :
    D ≤ 32*(j+1)*#(rough D (2^j)) := by
  apply thick (b := 3*j+14) hj
  · rw [pow_add,mul_comm 3 j,pow_mul,mul_comm _ (2^14)]
    have := Nat.lt_two_pow_self (n := j)
    exact Nat.mul_le_mul (by decide : 10240 ≤ (2:ℕ)^14) (Nat.pow_le_pow_left this 3)
  rwa [←pow_succ',←pow_mul]

theorem band (h : d ∈ rough D U) : D < d ∧ d ≤ 2*D :=
  mem_Ioc.mp (mem_filter.mp h).1

private theorem reduces (hd : d ∈ rough D U) (he : e ∈ rough D U)
    (ht : 0 < t) (hu : t ≤ U*D) (dv : d ∣ t) (ev : e ∣ t) : d ∣ e := by
  obtain ⟨m,rfl⟩ := ev
  have em := (band he).1
  have hr : m ≤ U := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < e by omega)
    rw [mul_comm e U]
    exact hu.trans (Nat.mul_le_mul_left _ em.le)
  have hc : Nat.Coprime d m := by
    apply Nat.coprime_of_dvd
    intro p hp dp mp
    have mp' := Nat.le_of_dvd (show 0 < m by
      by_contra! h
      rw [show m=0 by omega,mul_zero] at ht
      omega) mp
    exact (mem_filter.mp hd).2 p
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,mp'.trans hr⟩,hp⟩) dp
  exact hc.dvd_of_dvd_mul_right dv

/-- Sifting was only needed for the size assertion. Every one of
these step families is disjoint from all the others. -/
theorem unique (hd : d ∈ rough D U) (he : e ∈ rough D U)
    (ht : 0 < t) (hu : t ≤ U*D) (dv : d ∣ t) (ev : e ∣ t) : d=e :=
  Nat.dvd_antisymm (reduces hd he ht hu dv ev) (reduces he hd ht hu ev dv)

end Erdos195.Strait
