import Erdos195.StraitPass

/-! # Weighting distinct prime factors by logarithm -/

namespace Erdos195.Strait
open Finset

variable {P A : Finset ℕ} {p n U : ℕ}

theorem Table.prod_pos (h : Table P U) (t : A ⊆ P) : 0 < ∏ i ∈ A, i :=
  Finset.prod_pos fun i hi => (h i (t hi)).1.pos

theorem Table.log_product (h : Table P U) (t : A ⊆ P) :
    Real.log (↑(∏ i ∈ A, i) : ℝ) = ∑ i ∈ A, Real.log i := by
  push_cast
  apply Real.log_prod
  intro i hi
  exact_mod_cast (h i (t hi)).1.ne_zero

theorem Table.log_factors (h : Table P U) (hn : 1 ≤ n) (hu : n ≤ U) :
    ∑ p ∈ P, (if p ∣ n then Real.log p else 0) ≤ Real.log U := by
  rw [←sum_filter]
  let S := P.filter fun p => p ∣ n
  have t : S ⊆ P := filter_subset ..
  rw [←h.log_product t]
  have dvd : (∏ i ∈ S, i) ∣ n :=
    prod_primes_dvd n (fun i hi => Nat.prime_iff.mp (h i (t hi)).1)
      (fun _ hi => (mem_filter.mp hi).2)
  exact Real.log_le_log (by exact_mod_cast h.prod_pos t)
    (by exact_mod_cast (Nat.le_of_dvd hn dvd).trans hu)

theorem Table.sum_log (h : Table P U) :
    ∑ p ∈ P, ↑(U/p:ℕ)*Real.log p ≤ U*Real.log U := by
  calc
    _ = ∑ p ∈ P, ∑ i ∈ Icc 1 U, if p ∣ i then Real.log p else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [←sum_filter,sum_const,nsmul_eq_mul,count_dvd (h p hp).1]
    _ ≤ ∑ _ ∈ Icc 1 U, Real.log U := by
      rw [sum_comm]
      exact sum_le_sum fun _ hi => h.log_factors (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    _ = _ := by simp

theorem Table.budget (h : Table P U) (hu : 0 < U) :
    ∑ p ∈ P, Real.log p / p ≤ 2*Real.log U := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (U:ℝ))
  rw [Finset.mul_sum]
  have a (p : ℕ) (hp : p ∈ P) : (U:ℝ)*(Real.log p/p) ≤ 2*(↑(U/p:ℕ)*Real.log p) := by
    obtain ⟨q,v⟩ := h p hp
    have eq := Nat.mod_add_div U p
    have hh := Nat.mod_lt U q.pos
    have gg := Nat.le_mul_of_pos_right p (Nat.div_pos v q.pos)
    have k : (U:ℝ) ≤ 2*(↑(U/p:ℕ):ℝ)*p := by
      rw [mul_assoc,mul_comm (↑(U/p:ℕ):ℝ)]
      exact_mod_cast (show U ≤ 2*(p*(U/p)) by omega)
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by exact_mod_cast q.pos : 0 < (p:ℝ))).mpr
    have := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast q.pos)
    linarith only [mul_le_mul_of_nonneg_right k this]
  apply le_trans (sum_le_sum a)
  rw [←Finset.mul_sum]
  linarith only [h.sum_log]

end Erdos195.Strait
