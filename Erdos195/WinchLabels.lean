import Erdos195.WinchRows
import Mathlib.Data.Nat.Prime.Basic

/-!
# Many disjoint multiplicative step families

An elementary seven-prime sieve suffices. There is no estimate on the
size of a step after its small prime factors have been restored.
-/

namespace Erdos195.Winch
open Finset

def gauge (N k : ℕ) := 24*N+1+6*k

def struck (N p : ℕ) : Finset ℕ :=
  (range (4*N)).filter fun k => p ∣ gauge N k

def labels (N : ℕ) : Finset ℕ :=
  (range (4*N)).filter fun k => (gauge N k).Coprime (Nat.factorial 26)

variable {N p : ℕ}

theorem gap {i j : ℕ} (a : p.Coprime 6)
    (u : i ∈ struck N p) (v : j ∈ struck N p) (h : i < j) : p ≤ j-i := by
  have b := Nat.dvd_sub (mem_filter.mp v).2 (mem_filter.mp u).2
  rw [show gauge N j - gauge N i = 6*(j-i) by unfold gauge; omega] at b
  exact Nat.le_of_dvd (by omega) (a.dvd_of_dvd_mul_left b)

theorem sparse (a : p.Coprime 6) (b : 0 < p) (N : ℕ) :
    p*(struck N p).card ≤ 4*N+p-1 := by
  have m : (struck N p).card ≤ (range ((4*N+p-1)/p)).card := by
    refine card_le_card_of_injOn (fun i => i/p) ?_ ?_
    · intro i u
      have l := mem_range.mp (mem_filter.mp u).1
      apply mem_range.mpr
      change i/p < (4*N+p-1)/p
      exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le b).mpr (by
        rw [Nat.succ_mul]
        have := Nat.div_mul_le_self i p
        omega))
    intro i u j v e
    dsimp only at e
    have qa := Nat.mod_add_div i p
    have qb := Nat.mod_add_div j p
    have := Nat.mod_lt i b
    have := Nat.mod_lt j b
    rw [e] at qa
    rcases lt_trichotomy i j with l|l|l
    · have := gap a u v l
      omega
    · exact l
    have := gap a v u l
    omega
  rw [card_range] at m
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le b).mp m

theorem label_count (m : 21 ≤ N) : N ≤ (labels N).card := by
  have cover : range (4*N) ⊆ labels N ∪ struck N 5 ∪ struck N 7 ∪ struck N 11 ∪
      struck N 13 ∪ struck N 17 ∪ struck N 19 ∪ struck N 23 := by
    intro k h
    simp only [mem_union]
    by_cases v : k ∈ labels N
    · tauto
    by_contra! e
    have failed (p : ℕ) (u : Nat.Prime p) (o : k ∉ struck N p) :
        (gauge N k).Coprime p :=
      (u.coprime_iff_not_dvd.mpr fun t => o (mem_filter.mpr ⟨h,t⟩)).symm
    obtain ⟨⟨⟨⟨⟨⟨⟨_,e₁⟩,e₂⟩,e₃⟩,e₄⟩,e₅⟩,e₆⟩,e₇⟩ := e
    have w : (gauge N k).Coprime 6 := by
      rw [show gauge N k = 1+6*(4*N+k) by unfold gauge; omega]
      exact ((Nat.coprime_add_mul_left_right _ _ _).mpr (Nat.coprime_one_right _)).symm
    apply v
    refine mem_filter.mpr ⟨h,?_⟩
    refine Nat.Coprime.of_dvd_right
      (show Nat.factorial 26 ∣ (6*5*7*11*13*17*19*23)^23 by decide) ?_
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨w,failed 5 (by decide) e₁⟩,failed 7 (by decide) e₂⟩,
      failed 11 (by decide) e₃⟩,failed 13 (by decide) e₄⟩,
      failed 17 (by decide) e₅⟩,failed 19 (by decide) e₆⟩,failed 23 (by decide) e₇⟩
  have h := card_le_card cover
  rw [card_range] at h
  have q (A B : Finset ℕ) := card_union_le A B
  have := q (labels N) (struck N 5)
  have := q (labels N ∪ struck N 5) (struck N 7)
  have := q (labels N ∪ struck N 5 ∪ struck N 7) (struck N 11)
  have := q (labels N ∪ struck N 5 ∪ struck N 7 ∪ struck N 11) (struck N 13)
  have := q (labels N ∪ struck N 5 ∪ struck N 7 ∪ struck N 11 ∪ struck N 13) (struck N 17)
  have := q (labels N ∪ struck N 5 ∪ struck N 7 ∪ struck N 11 ∪ struck N 13 ∪
    struck N 17) (struck N 19)
  have := q (labels N ∪ struck N 5 ∪ struck N 7 ∪ struck N 11 ∪ struck N 13 ∪
    struck N 17 ∪ struck N 19) (struck N 23)
  have := sparse (p := 5) (by decide) (by decide) N
  have := sparse (p := 7) (by decide) (by decide) N
  have := sparse (p := 11) (by decide) (by decide) N
  have := sparse (p := 13) (by decide) (by decide) N
  have := sparse (p := 17) (by decide) (by decide) N
  have := sparse (p := 19) (by decide) (by decide) N
  have := sparse (p := 23) (by decide) (by decide) N
  omega

end Erdos195.Winch
