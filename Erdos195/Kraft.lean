import Erdos195.Layout
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# An alphabetic complete binary tree with variable leaf depths

The credit of a height h is 2^(W-d(h)), in integer units of the
finest grid W. Since requested depths are nondecreasing, when no
single leaf can be used there is an exact bisection of the budget.
-/

open Finset

namespace Erdos195.Thin.Coding

def credit (d : ℕ → ℕ) (W l u : ℕ) := ∑ h ∈ Ico l u, 2^(W-d h)

variable {d : ℕ → ℕ} {W l u t : ℕ}

theorem credit.pos (h : 0 < credit d W l u) : l < u := by
  by_contra! hle
  simp [credit,Finset.Ico_eq_empty_of_le hle] at h

theorem credit.split (hd : Monotone d) (hu : d u ≤ W) (ht : t < d l)
    (h : 2^(W-t) ≤ credit d W l u) :
    ∃ m : ℕ, l < m ∧ m < u ∧
      2^(W-(t+1)) ≤ credit d W l m ∧ 2^(W-(t+1)) ≤ credit d W m u := by
  let A := 2^(W-(t+1))
  have ha : 0 < A := by unfold A; positivity
  have hlu := credit.pos ((show 0 < 2^(W-t) by positivity).trans_le h)
  have := hd hlu.le
  have he : 2^(W-t) = 2*A := by
    rw [show W-t = W-(t+1)+1 by omega,pow_succ,mul_comm]
  have hex : ∃ i : ℕ, l ≤ i ∧ A ≤ credit d W l (i+1) := by
    refine ⟨u-1,by omega,?_⟩
    rw [show u-1+1 = u by omega]
    omega
  let i := Nat.find hex
  obtain ⟨hli,hgood⟩ : l ≤ i ∧ A ≤ credit d W l (i+1) := Nat.find_spec hex
  have hiu : i+1 ≤ u := by
    have hh : i ≤ u-1 := Nat.find_min' hex ⟨by omega,by
      rw [show u-1+1 = u by omega]
      omega⟩
    omega
  have hsmall : credit d W l i < A := by
    rcases hli.eq_or_lt with heq | hlt
    · rw [heq]
      simpa [credit] using ha
    by_contra! hge
    exact Nat.find_min hex (m := i-1) (show i-1 < i by omega)
      ⟨by omega,by rwa [show i-1+1 = i by omega]⟩
  have hdiv : 2^(W-d i) ∣ A :=
    pow_dvd_pow _ (Nat.sub_le_sub_left (ht.trans_le (hd hli)) W)
  have hprev : 2^(W-d i) ∣ credit d W l i := by
    apply Finset.dvd_sum
    intro j hj
    exact pow_dvd_pow _ (Nat.sub_le_sub_left (hd (mem_Ico.mp hj).2.le) W)
  have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hsmall) (Nat.dvd_sub hdiv hprev)
  have hplus : credit d W l (i+1) = credit d W l i + 2^(W-d i) := sum_Ico_succ_top hli _
  have hsum : credit d W l (i+1) + credit d W (i+1) u = credit d W l u :=
    sum_Ico_consecutive _ (by omega) hiu
  have hrem : A ≤ credit d W (i+1) u := by omega
  exact ⟨i+1,by omega,credit.pos (ha.trans_le hrem),hgood,hrem⟩

def Width (d : ℕ → ℕ) : Law := fun _ _ h j => d h ≤ j

/-- Only the first leaf when one fits, otherwise two recursively
filled subtrees. Surplus at the end of the range need not be used. -/
theorem fill {l u t : ℕ} (hd : Monotone d) (hu : d u ≤ W) (h : 2^(W-t) ≤ credit d W l u) :
    Nonempty (Layout (Width d) t l u) := by
  have hlu := credit.pos ((show 0 < 2^(W-t) by positivity).trans_le h)
  rcases le_or_gt (d l) t with ht | ht
  · exact ⟨Layout.leaf hlu (fun _ _ _ hj => ht.trans hj)⟩
  obtain ⟨m,hlm,hmu,h₁,h₂⟩ := credit.split hd hu ht h
  obtain ⟨R⟩ := fill hd ((hd hmu.le).trans hu) h₁
  obtain ⟨L⟩ := fill hd hu h₂
  exact ⟨R.join L⟩
termination_by u-l

end Erdos195.Thin.Coding
