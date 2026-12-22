import Erdos195.GaleSeam

/-! # The shorter conflict and its arithmetic charge -/

namespace Erdos195.Gale
open Erdos195.Span

/-- A small improvement requires a near collision between a bounded
multiple of the old length and a power of two. -/
structure Debit (d v : ℤ) : Prop where
  pos : 0 < v
  drop : v < d
  mark : ∃ c : ℤ, ∃ i : ℕ, 1 ≤ c ∧ c ≤ 20 ∧ (2:ℤ)^i ≤ 20*d ∧
    |c*d-2^i| ≤ 2*(d-v)

variable {m d s e c i : ℤ}

private theorem factor (hd : 1 < d) (ho : d%2=1) (k : ℕ) : ¬d ∣ (2:ℤ)^k := by
  intro h
  have dv := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow] at dv
  have hg : Nat.Coprime d.natAbs 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have := (hg.pow_right k).eq_one_of_dvd dv
  omega

/-- Pick the nearest odd multiple and a neighboring even multiple. -/
private theorem band (hd : 1 < d) (he : d < e) (hu : e ≤ m*d) (hm : m%2=0) :
    ∃ i c : ℤ, 0 < i ∧ i < m ∧ i%2=1 ∧ 1 ≤ c ∧ c ≤ m ∧
      |e-c*d| + |e-i*d| = d := by
  let j := (e-1)/(2*d)
  have hj : 0 ≤ j := Int.ediv_nonneg (by omega) (by omega)
  have lo : j*(2*d) < e := by
    have := Int.emod_nonneg (e-1) (by omega : 2*d ≠ 0)
    have := Int.ediv_mul_add_emod (e-1) (2*d)
    unfold j;omega
  have hi : e ≤ (j+1)*(2*d) := by
    have := (Int.ediv_lt_iff_lt_mul (by omega : 0 < 2*d)).mp (lt_add_one j)
    omega
  have hm' : 2*j < m := by
    apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ d)
    rw [mul_comm 2 j,mul_assoc]
    exact lo.trans_le hu
  by_cases h : e ≤ (2*j+1)*d
  · have hh : 1 ≤ 2*j := by
      by_contra! hbad
      rw [show 2*j+1=1 by omega,one_mul] at h;omega
    refine ⟨2*j+1,2*j,by omega,by omega,by omega,hh,hm'.le,?_⟩
    rw [show 2*j*d=j*(2*d) by ring,show (2*j+1)*d=j*(2*d)+d by ring] at *
    rw [abs_of_pos (by omega),abs_of_nonpos (by omega)]
    omega
  · refine ⟨2*j+1,2*j+2,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [show (2*j+2)*d=(j+1)*(2*d) by ring,show (2*j+1)*d=(j+1)*(2*d)-d by ring] at *
    rw [abs_of_nonpos (by omega),abs_of_pos (by omega)]
    omega

theorem shrink (hd : 1 < d) (ho : d%2=1) (hm : m%2=0) (high : m ≤ 20)
    (hs : 0 ≤ s) (hs' : s < d) (he : d < e) (hu : e ≤ m*d) (ev : e%2=0)
    (dy : Dy (e-s)) :
    ∃ i : ℤ, 0 < i ∧ i < m ∧ i%2=1 ∧ Debit d (min (d-s) |e-i*d|) := by
  obtain ⟨i,c,hi,hl,oi,hc,hc',eq⟩ := band hd he hu hm
  obtain ⟨k,hk⟩ := dy
  let v := min (d-s) |e-i*d|
  have op : (i*d)%2=1 := by rw [Int.mul_emod,oi,ho];decide
  have hv : 0 < v := lt_min (by omega) (abs_pos.mpr (by omega))
  have vs : s ≤ d-v := by unfold v;omega
  have vc : |e-c*d| ≤ d-v := by unfold v;omega
  have vt : |c*d-2^k| ≤ 2*(d-v) := by
    have := abs_le.mp vc
    rw [←hk,abs_le];omega
  have hn : v < d := by
    by_contra! bad
    have := abs_le.mp vt
    exact factor hd ho k ⟨c,by rw [mul_comm];omega⟩
  have up : m*d ≤ 20*d := mul_le_mul_of_nonneg_right high (by omega)
  exact ⟨i,hi,hl,oi,hv,hn,c,k,hc,by omega,by omega,vt⟩

end Erdos195.Gale
