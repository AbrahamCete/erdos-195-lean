import Erdos195.StraitLog

/-! # Most of the squarefree reciprocal weight is on small products -/

namespace Erdos195.Strait
open Finset

noncomputable def atom (S : Finset ℕ) := (↑(∏ p ∈ S, p) : ℝ)⁻¹
noncomputable def load (P : Finset ℕ) := ∏ p ∈ P, (1+(p:ℝ)⁻¹)

variable {P A : Finset ℕ} {p n U : ℕ}

theorem atom_nonneg (S : Finset ℕ) : 0 ≤ atom S := by unfold atom;positivity
theorem load_pos (P : Finset ℕ) : 0 < load P := by unfold load;positivity

theorem atom_add (h : p ∉ A) : atom (insert p A) = (p:ℝ)⁻¹ * atom A := by
  simp [atom,prod_insert h,mul_comm]

theorem load_add (h : p ∉ P) : load (insert p P) = (1+(p:ℝ)⁻¹)*load P :=
  prod_insert h

theorem sum_atom (P : Finset ℕ) : ∑ S ∈ P.powerset, atom S = load P := by
  unfold load
  rw [prod_one_add]
  exact sum_congr rfl fun S _ => by simp [atom,prod_inv_distrib]

noncomputable def cost (S : Finset ℕ) := atom S * Real.log (↑(∏ i ∈ S, i) : ℝ)

theorem Table.cost_add (h : Table (insert p P) U) (hn : p ∉ P) (t : A ⊆ P) :
    cost (insert p A) = (p:ℝ)⁻¹*(cost A + atom A*Real.log p) := by
  have na : p ∉ A := fun v => hn (t v)
  unfold cost
  rw [atom_add na,h.log_product (insert_subset_insert p t),h.down.log_product t,sum_insert na]
  ring

theorem Table.weighted (h : Table P U) :
    ∑ S ∈ P.powerset, cost S ≤ load P * ∑ p ∈ P, Real.log p / p := by
  induction P using Finset.induction_on with
  | empty => simp [cost]
  | @insert p P hn ih =>
    have e : ∑ S ∈ P.powerset, cost (insert p S) =
        (p:ℝ)⁻¹*((∑ S ∈ P.powerset, cost S)+load P*Real.log p) := by
      rw [←sum_atom,Finset.sum_mul,←sum_add_distrib,Finset.mul_sum]
      exact sum_congr rfl fun _ ht => h.cost_add hn (mem_powerset.mp ht)
    rw [sum_powerset_insert hn,e,load_add hn,sum_insert hn]
    have h₀ := h p (mem_insert_self ..)
    have h₁ := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast h₀.1.pos)
    rw [div_eq_mul_inv]
    have l := load_pos P
    have q : 0 ≤ (p:ℝ)⁻¹ := by positivity
    linarith only [mul_le_mul_of_nonneg_left (ih h.down) (show (0:ℝ) ≤ 1+(p:ℝ)⁻¹ by positivity),
      mul_nonneg (mul_nonneg l.le h₁) (sq_nonneg ((p:ℝ)⁻¹))]

theorem cost_nonneg (h : Table P U) (t : A ⊆ P) : 0 ≤ cost A :=
  mul_nonneg (atom_nonneg A) (Real.log_nonneg (by exact_mod_cast h.prod_pos t))

end Erdos195.Strait
