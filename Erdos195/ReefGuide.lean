import Erdos195.BranchGrid

/-!
# Rescuing an arbitrary dyadic column with two free low digits

The cost can depend on the entire history. Every `N` steps we can
return to the old cost, *after* learning the first two new digits.
There is no bound on the number, measure or thickness of expensive
columns. The two children can each cost the full parental bill.
-/

namespace Erdos195.Reef
open Branch

structure Guide (N : ℕ) where
  size : 2 ≤ N
  cost : ℕ → ℤ → ℕ
  zero : ∀ r, cost 0 r = 0
  congr : ∀ {k : ℕ} {x y : ℤ}, (2:ℤ)^k ∣ x-y → cost k x = cost k y
  step : ∀ k r, cost (k+1) r ≤ cost k r + 1
  lift : ∀ k r, N ∣ k → ∃ z, cost (k+N) (r+2^(k+2)*z) ≤ cost k r

namespace Guide
variable {N k : ℕ} (a : Guide N)

def rev : Guide N where
  size := a.size
  cost := fun k r => a.cost k (-r)
  zero _ := a.zero _
  congr := fun {_} {x y} h => a.congr (by rw [show -x- -y= -(x-y) by ring];exact dvd_neg.mpr h)
  step _ _ := a.step _ _
  lift := by
    intro k r hk
    obtain ⟨z,hz⟩ := a.lift k (-r) hk
    exact ⟨-z,by rw [mul_neg,show -(r+ -(2^(k+2)*z)) = -r+2^(k+2)*z by ring];exact hz⟩

theorem grow (k d : ℕ) (r : ℤ) : a.cost (k+d) r ≤ a.cost k r + d := by
  induction d with
  | zero => simp
  | succ d ih => exact (a.step _ _).trans (Nat.succ_le_succ ih)

theorem bound (k : ℕ) (r : ℤ) : a.cost k r ≤ k := by simpa [a.zero] using a.grow 0 k r

theorem translate (k : ℕ) (r z : ℤ) : a.cost k (2^k*z+r) = a.cost k r :=
  a.congr ⟨z,by ring⟩

def cap (N : ℕ) := 12*N+26

noncomputable def charge (C : ℕ) : Weight :=
  fun k r => (2:ℝ)^(a.cost k r) / 2^(k+C)

theorem rev_charge (C : ℕ) : a.rev.charge C = reverse (a.charge C) := rfl

theorem charge_nonneg (C : ℕ) (k : ℕ) (r : ℤ) : 0 ≤ a.charge C k r := by unfold charge;positivity

theorem charge_weak (C : ℕ) : Weak (a.charge C) := by
  intro k r z
  have he : a.cost (k+1) (2^k*z+r) ≤ a.cost k r+1 :=
    (a.step _ _).trans_eq (by rw [a.translate])
  have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
  unfold charge
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [show k+1+C=k+C+1 by omega,pow_succ _ (k+C)]
  rw [pow_succ] at this
  nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (2:ℝ)^(k+C))]

theorem charge_live {C : ℕ} (k d : ℕ) (r : ℤ) (hc : a.cost k r + d ≤ C) :
    a.charge C k r * 2^(k+d) ≤ 1 := by
  unfold charge
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem charge_paid {C : ℕ} (k : ℕ) (r : ℤ) (h : a.charge C k r * 2^k ≤ 8) :
    a.cost k r ≤ C + 3 := by
  unfold charge at h
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),←pow_add,
    show (8:ℝ)=2^3 by norm_num,←pow_add] at h
  have := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h
  omega

noncomputable def tax : Weight := a.charge (cap N)

theorem rev_tax : a.rev.tax = reverse a.tax := rfl

theorem nonneg (k : ℕ) (r : ℤ) : 0 ≤ a.tax k r := a.charge_nonneg _ _ _

theorem weak : Weak a.tax := a.charge_weak _

theorem live (k d : ℕ) (r : ℤ) (hc : a.cost k r + d ≤ cap N) :
    a.tax k r * 2^(k+d) ≤ 1 := a.charge_live _ _ _ hc

theorem paid (k : ℕ) (r : ℤ) (h : a.tax k r * 2^k ≤ 8) :
    a.cost k r ≤ cap N + 3 := a.charge_paid _ _ h

end Guide

end Erdos195.Reef
