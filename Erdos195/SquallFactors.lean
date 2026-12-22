import Erdos195.SquallMesh
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central

/-!
# Many individually prescribed divisors require many steps

Every integer through 2D has a multiple in (D,2D]. Instead of a
bound on the divisor function we use the exponent of each prime in
the central binomial coefficient. The argument keeps multiplicities.
-/

namespace Erdos195.Squall
open Finset Nat

variable {D M s k : ℕ}

theorem middle (D : ℕ) : 2^D ≤ centralBinom D := by
  induction D with
  | zero => simp
  | succ D ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos D)
    rw [succ_mul_centralBinom_succ,pow_succ]
    calc
      _ = 2*(D+1)*2^D := by rw [Nat.succ_eq_add_one];ring
      _ ≤ _ := by gcongr;omega

theorem upper_multiple {m : ℕ} (hm : 0 < m) (hi : m ≤ 2*D) :
    ∃ d : ℕ, D < d ∧ d ≤ 2*D ∧ m ∣ d := by
  by_cases h : D < m
  · exact ⟨m,h,hi,dvd_rfl⟩
  refine ⟨(D/m+1)*m,(Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _),?_,dvd_mul_left _ _⟩
  rw [Nat.add_mul,one_mul]
  have := Nat.div_mul_le_self D m
  omega

theorem divisors (hd : 0 < D) (hm : 0 < M)
    (h : ∀ d : ℕ, D < d → d ≤ 2*D → d^s ∣ M) :
    (centralBinom D)^s ∣ M := by
  apply (factorization_prime_le_iff_dvd (pow_ne_zero _ (centralBinom_ne_zero _)) hm.ne').mp
  intro p hp
  have he := Nat.pow_log_le_self p (show 2*D ≠ 0 by omega)
  obtain ⟨d,hlo,hhi,hg⟩ := upper_multiple (pow_pos hp.pos _) he
  have hh := dvd_trans (pow_dvd_pow_of_dvd hg s) (h d hlo hhi)
  rw [←pow_mul,hp.pow_dvd_iff_le_factorization hm.ne'] at hh
  rw [factorization_pow,Finsupp.smul_apply,smul_eq_mul,centralBinom_eq_two_mul_choose,
    mul_comm s]
  exact (Nat.mul_le_mul_right s Nat.factorization_choose_le_log).trans hh

variable {ι : Type*} {S : Finset ι} {f : ι → ℕ}

theorem yield_count (hd : 0 < D) (h : ∀ i ∈ S, 0 < f i ∧ f i ≤ 2^k)
    (v : ∀ d : ℕ, D < d → d ≤ 2*D → s ≤ #{i ∈ S | d ∣ f i}) :
    D*s ≤ k*S.card := by
  let M := ∏ i ∈ S, f i
  have hm : 0 < M := prod_pos fun i hi => (h i hi).1
  have hh : centralBinom D ^ s ∣ M := by
    apply divisors hd hm
    intro d lo hi
    let V := S.filter fun i => d ∣ f i
    have hg : d^V.card ∣ ∏ i ∈ V, f i := by
      simpa using prod_dvd_prod_of_dvd (s := V) (fun _ => d) f
        (fun i hi => (mem_filter.mp hi).2)
    exact (Nat.pow_dvd_pow d (v d lo hi)).trans (hg.trans
      (prod_dvd_prod_of_subset V S f (filter_subset ..)))
  apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
  calc
    _ = (2^D)^s := pow_mul ..
    _ ≤ centralBinom D ^ s := Nat.pow_le_pow_left (middle D) s
    _ ≤ M := Nat.le_of_dvd hm hh
    _ ≤ ∏ _i ∈ S, 2^k := prod_le_prod fun i hi => (h i hi).2
    _ = _ := by rw [prod_const,pow_mul]

end Erdos195.Squall
