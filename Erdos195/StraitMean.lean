import Erdos195.StraitDensity

/-! # A linear-in-log Euler bound via a first logarithmic moment -/

namespace Erdos195.Strait
open Finset

variable {P : Finset ℕ} {U j : ℕ}

theorem Table.light (h : Table P U) (hu : 1 < U) :
    load P ≤ 2*∑ A ∈ P.powerset with (∏ i ∈ A, i) ≤ U^4, atom A := by
  let f (A : Finset ℕ) := (∏ i ∈ A, i) ≤ U^4
  have g : (4*Real.log U)*(∑ A ∈ P.powerset with ¬f A, atom A) ≤
      ∑ A ∈ P.powerset, cost A := by
    rw [Finset.mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun A => ¬f A) P.powerset)
      (fun A ha _ => cost_nonneg h (mem_powerset.mp ha)))
    apply sum_le_sum
    intro A ha
    obtain ⟨_,v⟩ := mem_filter.mp ha
    unfold f at v
    have gg := Real.log_le_log (by positivity : 0 < (U:ℝ)^4)
      (show (U:ℝ)^4 ≤ ↑(∏ i ∈ A, i) by exact_mod_cast le_of_not_ge v)
    rw [Real.log_pow] at gg
    rw [show (↑(4:ℕ):ℝ)=4 by norm_num] at gg
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left gg (atom_nonneg A)
  have v := g.trans (h.weighted.trans (mul_le_mul_of_nonneg_left
    (h.budget (by omega)) (load_pos P).le))
  have s := sum_filter_add_sum_filter_not P.powerset f atom
  rw [sum_atom] at s
  apply le_of_mul_le_mul_left _ (Real.log_pos (show (1:ℝ)<U by exact_mod_cast hu))
  unfold f at v s
  linarith only [v,congrArg (fun z => Real.log U*z) s]

theorem Table.load_bound (h : Table P (2^j)) (hj : 0 < j) :
    load P ≤ 2*(4*(j:ℝ)+1) := by
  have hu : 1 < (2:ℕ)^j := one_lt_pow₀ (by decide) hj.ne'
  apply (h.light hu).trans
  have v := h.thin (j := 4*j) (P.powerset.filter fun A => (∏ i ∈ A, i) ≤ (2^j)^4)
    (fun A ha => ⟨mem_powerset.mp (mem_filter.mp ha).1,by
      rw [mul_comm,pow_mul];exact (mem_filter.mp ha).2⟩)
  push_cast at v
  exact mul_le_mul_of_nonneg_left v (by norm_num)

/-- A finite elementary form of the needed Mertens inequality. -/
theorem Table.survival (h : Table P (2^j)) (hj : 0 < j) :
    1 ≤ 16*((j:ℝ)+1)*rate P := by
  have h₀ := h.balance (Nat.one_le_pow _ _ (by decide))
  have v := h.load_bound hj
  have g := h.rate_bounds.1
  linarith only [g,h₀,mul_le_mul_of_nonneg_right v g]

end Erdos195.Strait
