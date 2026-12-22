import Erdos195.SquallFactors

/-! # Sifting a block of integers, one prime at a time -/

namespace Erdos195.Strait
open Finset

/-- All moduli in a finite prime table avoid 0 and 1. -/
def Table (P : Finset ℕ) (U : ℕ) := ∀ p ∈ P, p.Prime ∧ p ≤ U

def clean (P : Finset ℕ) (x : ℕ) := ∀ p ∈ P, ¬p ∣ x
instance (P : Finset ℕ) (x : ℕ) : Decidable (clean P x) := by unfold clean;infer_instance

def sift (P : Finset ℕ) (n : ℕ) := (Icc 1 n).filter (clean P)

variable {P : Finset ℕ} {p q U n : ℕ}

theorem Table.down (h : Table (insert p P) U) : Table P U :=
  fun i hi => h i (mem_insert_of_mem hi)

theorem clean.mul (ht : Table P U) (hp : p.Prime) (hn : p ∉ P) (x : ℕ) :
    clean P (p*x) ↔ clean P x := by
  constructor
  · intro h q hq dv
    exact h q hq (dvd_mul_of_dvd_right dv _)
  intro h q hq dv
  rcases ((ht q hq).1.dvd_mul.mp dv) with e|e
  · exact hn ((Nat.prime_dvd_prime_iff_eq (ht q hq).1 hp).mp e ▸ hq)
  exact h q hq e

theorem multiples (ht : Table P U) (hp : p.Prime) (hn : p ∉ P) (n : ℕ) :
    #{x ∈ sift P n | p ∣ x} = #(sift P (n/p)) := by
  symm
  apply card_bij (fun i _ => p*i)
  · intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    obtain ⟨u,v⟩ := mem_Icc.mp hi
    have := (Nat.le_div_iff_mul_le hp.pos).mp v
    rw [mul_comm] at this
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos u,this⟩,(clean.mul ht hp hn i).mpr h⟩,dvd_mul_right ..⟩
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e
  intro x hx
  obtain ⟨hx,⟨t,rfl⟩⟩ := mem_filter.mp hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨u,v⟩ := mem_Icc.mp hx
  refine ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,(clean.mul ht hp hn t).mp h⟩,rfl⟩
  · by_contra! e
    rw [show t=0 by omega,mul_zero] at u
    omega
  · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])

theorem cross (ht : Table P U) (hp : p.Prime) (hn : p ∉ P) (n : ℕ) :
    #(sift (insert p P) n) + #(sift P (n/p)) = #(sift P n) := by
  have g : sift (insert p P) n = (sift P n).filter fun x => ¬p ∣ x := by
    ext x
    simp [sift,clean,and_assoc,and_comm,and_left_comm]
  rw [g,←multiples ht hp hn,add_comm]
  exact card_filter_add_card_filter_not _

theorem count_dvd (hp : p.Prime) (n : ℕ) : #{x ∈ Icc 1 n | p ∣ x} = n/p := by
  have g := multiples (P := ∅) (U := n) (by simp [Table]) hp (by simp) n
  have e (k : ℕ) : sift ∅ k = Icc 1 k := by ext;simp [sift,clean]
  simpa [e] using g

end Erdos195.Strait
