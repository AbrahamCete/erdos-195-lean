import Erdos195.Box
import Mathlib.Tactic.Linarith

/-! # A two-way charging lemma for products -/

namespace Erdos195.Parallel

open Torrent Finset

/-- Each ordered choice of two distinct rows and one column must be
charged to one of four tests. The row test varies the column, and
the column test varies the first row. -/
theorem pressure {A B : Finset ℤ} {n Q : ℕ} (hA : A.card = n) (hB : B.card = n)
    (U V : ℤ → ℤ → ℤ → Prop)
    (hu : ∀ a ∈ A, ∀ t ∈ A, Few Q (fun b => b ∈ B ∧ U a t b))
    (hv : ∀ t ∈ A, ∀ b ∈ B, Few Q (fun a => a ∈ A ∧ V a t b))
    (hit : ∀ a ∈ A, ∀ t ∈ A, ∀ b ∈ B, a ≠ t → U a t b ∨ V a t b ∨ U t a b ∨ V t a b) :
    n ≤ 4*Q+1 := by
  classical
  let F (a t : ℤ) := #{b ∈ B | U a t b} + #{b ∈ B | V a t b}
  have local_bound (t : ℤ) (ht : t ∈ A) : ∑ a ∈ A, F a t ≤ n*Q+n*Q := by
    unfold F
    rw [sum_add_distrib]
    apply Nat.add_le_add
    · have h (a : ℤ) (ha : a ∈ A) : #{b ∈ B | U a t b} ≤ Q :=
        (hu _ ha _ ht).bound _ (fun _ hb => mem_filter.mp hb)
      simpa only [sum_const,smul_eq_mul,hA] using sum_le_sum h
    · have h (b : ℤ) (hb : b ∈ B) : #{a ∈ A | V a t b} ≤ Q :=
        (hv _ ht _ hb).bound _ (fun _ ha => mem_filter.mp ha)
      have hh := sum_le_sum h
      rw [sum_const,smul_eq_mul,hB] at hh
      simp only [card_filter] at hh ⊢
      rw [sum_comm]
      exact hh
  have cap : ∑ t ∈ A, ∑ a ∈ A, F a t ≤ n*(n*Q+n*Q) := by
    simpa only [sum_const,smul_eq_mul,hA] using sum_le_sum local_bound
  have hp (t : ℤ) (ht : t ∈ A) (a : ℤ) (ha : a ∈ A) :
      n ≤ (if a = t then n else 0) + F a t + F t a := by
    by_cases h : a = t
    · rw [ite_eq_left h]; omega
    rw [ite_eq_right h,zero_add]
    have hh (b : ℤ) (hb : b ∈ B) : 1 ≤
        ((if U a t b then 1 else 0) + (if V a t b then 1 else 0)) +
        ((if U t a b then 1 else 0) + (if V t a b then 1 else 0)) := by
      rcases hit _ ha _ ht _ hb h with h | h | h | h <;> rw [ite_eq_left h] <;> omega
    simpa only [sum_const,smul_eq_mul,hB,mul_one,sum_add_distrib,F,card_filter]
      using sum_le_sum hh
  have row (t : ℤ) (ht : t ∈ A) :
      n*n ≤ n + ∑ a ∈ A, F a t + ∑ a ∈ A, F t a := by
    simpa only [sum_const,smul_eq_mul,hA,sum_add_distrib,sum_ite_eq',ite_eq_left ht]
      using sum_le_sum (hp t ht)
  have he := sum_le_sum row
  rw [sum_const,smul_eq_mul,hA,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,hA,
      sum_comm (f := F)] at he
  by_contra! h
  have hpos : 0 < n*n := by
    have : 0 < n := by omega
    positivity
  have := Nat.mul_lt_mul_of_pos_left h hpos
  nlinarith

end Erdos195.Parallel
