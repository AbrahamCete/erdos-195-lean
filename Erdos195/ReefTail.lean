import Erdos195.ReefGuide

/-! # Restarting at any aligned prefix -/

namespace Erdos195.Reef

namespace Guide
variable {N k : ℕ} (a : Guide N)

def tail (hk : N ∣ k) (r : ℤ) : Guide N where
  size := a.size
  cost i y := a.cost (k+i) (2^k*y+r) - a.cost k r
  zero _ := by rw [Nat.add_zero,a.translate,Nat.sub_self]
  congr := by
    rintro i x y ⟨z,hz⟩
    have hh : (2:ℤ)^(k+i) ∣ 2^k*x+r-(2^k*y+r) :=
      ⟨z,by rw [pow_add,show 2^k*x+r-(2^k*y+r)=2^k*(x-y) by ring,hz];ring⟩
    rw [a.congr hh]
  step := by
    intro i y
    rw [←Nat.add_assoc]
    have := a.step (k+i) (2^k*y+r)
    omega
  lift := by
    intro i y hi
    obtain ⟨z,hz⟩ := a.lift (k+i) (2^k*y+r) (dvd_add hk hi)
    refine ⟨z,?_⟩
    rw [←Nat.add_assoc,show 2^k*(y+2^(i+2)*z)+r=2^k*y+r+2^(k+i+2)*z by
      rw [add_assoc k,pow_add _ k];ring]
    exact Nat.sub_le_sub_right hz _

theorem extend (hk : N ∣ k) (r : ℤ) (m : ℕ) :
    ∃ b : ℤ, (2:ℤ)^k ∣ b-r ∧ a.cost (k+N*m) b ≤ a.cost k r := by
  induction m with
  | zero => exact ⟨r,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨b,hb,hc⟩ := ih
    obtain ⟨z,hz⟩ := a.lift (k+N*m) b (dvd_add hk (dvd_mul_right _ _))
    refine ⟨b+2^(k+N*m+2)*z,?_,by rw [Nat.mul_succ,←Nat.add_assoc];exact hz.trans hc⟩
    rw [show b+2^(k+N*m+2)*z-r=(b-r)+2^(k+N*m+2)*z by ring]
    exact dvd_add hb (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)

theorem clean (m : ℕ) : ∃ r, a.cost (N*m) r=0 := by
  obtain ⟨b,_,h⟩ := a.extend (dvd_zero N) 0 m
  exact ⟨b,by simpa [a.zero] using h⟩

end Guide

end Erdos195.Reef
