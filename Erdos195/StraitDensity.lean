import Erdos195.StraitHarmonic

/-! # An elementary lower bound for the product of prime survival rates -/

namespace Erdos195.Strait
open Finset

noncomputable def rate (P : Finset ℕ) := ∏ p ∈ P, (1-(p:ℝ)⁻¹)

variable {P : Finset ℕ} {U j : ℕ}

theorem Table.rate_bounds (h : Table P U) : 0 ≤ rate P ∧ rate P ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp [rate]
  | @insert p P hn ih =>
    have h₀ : (1:ℝ) ≤ p := by exact_mod_cast (h p (mem_insert_self ..)).1.pos
    have hu : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₀
    rw [rate,prod_insert hn]
    obtain ⟨hl,hh⟩ := ih h.down
    exact ⟨mul_nonneg (by linarith) hl,(mul_le_of_le_one_left hl
      (sub_le_self _ (by positivity))).trans hh⟩

private theorem scale (h : Table P U) (hu : 1 ≤ U) :
    (↑U+1:ℝ)/(2*U) ≤ rate P * load P := by
  induction U generalizing P with
  | zero => omega
  | succ n ih =>
    by_cases hn : n=0
    · have hp : P = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have := (h i hi).1.two_le
        have := (h i hi).2
        omega
      simp [hp,hn,rate,load]
    have t : Table (P.erase (n+1)) n := by
      intro i hi
      obtain ⟨e,g⟩ := mem_erase.mp hi
      obtain ⟨u,v⟩ := h i g
      exact ⟨u,by omega⟩
    have g := ih t (by omega)
    have h₀ : 0 < (n:ℝ) := by positivity
    push_cast
    by_cases e : n+1 ∈ P
    · nth_rw 1 [←insert_erase e]
      nth_rw 2 [←insert_erase e]
      rw [rate,prod_insert (notMem_erase _ _),load_add (notMem_erase _ _)]
      push_cast
      have g₀ : 0 ≤ 1-((n:ℝ)+1)⁻¹ :=
        sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
      have z := mul_le_mul_of_nonneg_left g
        (mul_nonneg g₀ (show 0 ≤ 1+((n:ℝ)+1)⁻¹ by positivity))
      unfold rate at z
      refine le_trans (le_of_eq ?_) (z.trans_eq (by ring))
      field_simp
      ring
    rw [erase_eq_of_notMem e] at g
    apply le_trans _ g
    field_simp
    linarith

theorem Table.balance (h : Table P U) (hu : 1 ≤ U) : 1 ≤ 2*rate P*load P := by
  have g : (1:ℝ)/2 ≤ (↑U+1:ℝ)/(2*U) := by
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)*U)).mpr
    linarith
  linarith only [g.trans (scale h hu)]

end Erdos195.Strait
