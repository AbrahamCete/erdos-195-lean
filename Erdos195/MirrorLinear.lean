import Erdos195.MirrorPairs
import Erdos195.MirrorFinite

/-!
# A weak-type linear law for ordered triple centres

In any time window of width N, all but an arbitrarily small proportion
of the visits have a number of arms linear in N. The constant depends
only on the exceptional proportion, not on the ranking or time origin.
-/

open Finset

namespace Erdos195.Mirror

open Runs

variable {p : Ranking} {B : Finset ℤ} {m k N O : ℕ}

/-- Quantitative power estimate. Optimizing k gives exponent log₉ 6 in N
and exponent 1−log₉ 6 in the allowed number m of triples. -/
theorem weak_type (hp : Function.Injective p) (h4 : FourFree p)
    (ht : During p O N B) (hm : 0 < m)
    (hl : ∀ b ∈ B, #(arms hp 1 0 b) ≤ m)
    (hn : N ≤ m*9^k) :
    #B ≤ 4000*m*6^k := by
  let W := sample hp (O+N) 1 0 0
  have sub : B ⊆ W := fun b hb => mem_filter.mpr
    ⟨mem_old.mpr (ht b hb).2,Or.inl (one_dvd _)⟩
  apply finite_window hp (Event.Valid.of_free h4) sub ht hm _ hn
  intro b hb
  unfold W
  rw [sample_eq hp (ht b hb).2 (one_dvd _),loss_eq]
  exact hl b hb

/-- Supply a quantitative scale parameter and a nonzero budget. -/
theorem tune (D : ℕ) :
    ∃ k : ℕ, D*6^k ≤ 9^k := by
  refine ⟨2*D,?_⟩
  rw [pow_mul,pow_mul 9]
  have h := Nat.mul_le_mul_right ((6^2)^D) (Nat.lt_pow_self (n := D) (a := 2) (by decide)).le
  rw [← mul_pow] at h
  exact h.trans (Nat.pow_le_pow_left (by decide) _)

theorem block_size (h : 9^k ≤ N) :
    ∃ m : ℕ, 0 < m ∧ N ≤ m*9^k ∧ m*9^k ≤ 2*N := by
  refine ⟨N/9^k+1,Nat.succ_pos _,?_⟩
  have := Nat.mod_add_div N (9^k)
  have := Nat.mod_lt N (show 0 < 9^k by positivity)
  rw [add_mul,one_mul,mul_comm (N/9^k)]
  omega

noncomputable def starts (hp : Function.Injective p) (b : ℤ) :=
  (old hp (p b)).filter (fun a => p b < p (2*b-a))

theorem mem_starts {hp : Function.Injective p} {a b : ℤ} :
    a ∈ starts hp b ↔ p a < p b ∧ p b < p (2*b-a) := by
  simp only [starts,mem_filter,mem_old]

theorem starts_eq (hp : Function.Injective p) (b : ℤ) :
    arms hp 1 0 b = starts hp b := by
  ext a
  simp only [mem_arms,mem_starts]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,Or.inl (one_dvd _)⟩⟩

/-- At every window width N≥9^k, at most N/D visits can be centres of
at most N/9^k ordered triples. The conclusion is valid even for sparse
injective rankings, with the density normalized by the window width. -/
theorem scale {D : ℕ} (h : 8000*D*6^k ≤ 9^k)
    (hp : Function.Injective p) (h4 : FourFree p) (hn : 9^k ≤ N) (ht : During p O N B)
    (he : ∀ b ∈ B, 9^k*#(starts hp b) ≤ N) :
    D*#B ≤ N := by
  obtain ⟨m,hm,hlo,hhi⟩ := block_size hn
  have hl (b : ℤ) (hb : b ∈ B) : #(arms hp 1 0 b) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 9^k by positivity)
    rw [starts_eq,mul_comm _ m]
    exact (he b hb).trans hlo
  have hh := Nat.mul_le_mul_left D (weak_type hp h4 ht hm hl hlo)
  nlinarith only [hh,Nat.mul_le_mul_left m h,hhi]


/-- At every window width N≥C, at most N/D visits can be centres of
at most N/C ordered triples. The conclusion is valid even for sparse
injective rankings, with the density normalized by the window width. -/
theorem linear (D : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {p : Ranking} (hp : Function.Injective p), FourFree p →
      ∀ {O N : ℕ} {B : Finset ℤ}, C ≤ N → During p O N B →
        (∀ b ∈ B, C*#(starts hp b) ≤ N) → D*#B ≤ N := by
  obtain ⟨k,hk⟩ := tune (8000*D)
  refine ⟨9^k,by positivity,?_⟩
  intro p hp h4 O N B hn ht he
  exact scale hk hp h4 hn ht he

end Erdos195.Mirror
