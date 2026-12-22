import Erdos195.SwellFiled

/-! # The cell-average bill in physical coordinates -/

namespace Erdos195.Swell
open Erdos195.Span Shoal Finset

noncomputable def due (Γ : ℕ → ℕ) (B : Tags) (E : ℝ) (k : ℕ) (r : ℤ) :=
  tax Γ B E k r * 2^k

variable {B : Tags} {Γ : ℕ → ℕ} {E : ℝ} {k : ℕ} {r : ℤ}

private theorem halves (g : ℤ → ℝ) {d : ℤ} :
    (∑ x ∈ row (d*2), g x) = ∑ x ∈ row d, (g x + g (d+x)) := by
  rw [sum_add_distrib]
  unfold row
  rw [sum_Ico_add,zero_add]
  have he : Ico 0 (d*2) = Ico 0 d ∪ Ico d (d+d) := by
    ext x;rw [mem_union,mem_Ico,mem_Ico,mem_Ico];omega
  rw [he,sum_union (by
    intro x hx hy a ha
    have := (mem_Ico.mp (hx ha)).2
    have := (mem_Ico.mp (hy ha)).1
    omega)]

theorem due_nonneg (he : 0 ≤ E) : 0 ≤ due Γ B E k r :=
  mul_nonneg (mul_nonneg (by positivity) (reserve_nonneg _ _ _ _ _)) (by positivity)

theorem due_eq {s : ℤ} (h : 2^k ∣ s-r) : due Γ B E k s = due Γ B E k r := by
  have hh : inside B k s = inside B k r := by
    funext j
    apply filter_congr
    intro b _
    constructor
    · intro hg
      exact show 2^k ∣ b-r by rw [show b-r=(b-s)+(s-r) by ring];exact dvd_add hg h
    · intro hg
      exact show 2^k ∣ b-s by rw [show b-s=(b-r)-(s-r) by ring];exact dvd_sub hg h
  simp only [due,tax,reserve,hh]

theorem due_sum (ht : Summable (loadAt Γ B)) (he : 0 ≤ E) (i : ℕ) (k : ℕ) (r : ℤ) :
    ∑ x ∈ row (2^i), due Γ B E (k+i) (2^k*x+r) ≤ (2:ℝ)^i*due Γ B E k r := by
  induction i with
  | zero =>
    have hh : row 1 = {0} := by ext x;rw [mem_row,mem_singleton];omega
    simp [hh]
  | succ i ih =>
    rw [pow_succ,halves,pow_succ, mul_right_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 2))
    rw [sum_mul]
    apply sum_le_sum
    intro x _
    have hs := tax_split ht he (k+i) (2^k*x+r) 0
    simp only [mul_zero,zero_add,sub_zero,mul_one] at hs
    rw [←add_assoc k i,show 2^k*(2^i+x)+r = 2^(k+i)+(2^k*x+r) by rw [pow_add];ring]
    unfold due
    rw [pow_succ,←add_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (by positivity)

theorem due_q (ht : Summable (loadAt Γ B)) (he : 0 ≤ E) (k : ℕ) (r : ℤ) :
    ∑ x ∈ row Q, due Γ B E (k+40) (2^k*x+r) ≤ Q*due Γ B E k r := by
  rw [show Q = 2^40 by decide,Int.cast_pow,Int.cast_ofNat]
  exact due_sum ht he 40 k r

theorem due_first (he : 0 < E) (hs : Small Γ B (256*E)) :
    Summable (loadAt Γ B) ∧ due Γ B E 0 0 ≤ 1/32 := by
  have hh (S : Finset ℕ) : ∑ i ∈ S, loadAt Γ B i ≤ 1/(256*E) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hs S
  have hg : 0 ≤ loadAt Γ B := fun i => loadAt_nonneg Γ B i
  have hl := Real.tsum_le_of_sum_le hg hh
  rw [le_div_iff₀ (by positivity)] at hl
  have hi : inside B 0 0 = B := by funext i;simp [inside,Shoal.cell]
  refine ⟨summable_of_sum_le hg hh,?_⟩
  simp only [due,tax,reserve,hi,Nat.add_zero,pow_zero,mul_one]
  linarith

end Erdos195.Swell
