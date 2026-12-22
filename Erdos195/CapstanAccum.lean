import Erdos195.CapstanTime
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Disjoint radial charges for one fixed middle shell

A common time price may be paid at small negative sites. Neither of the
other two prices can be paid by reusing the same site at several scales.
-/

namespace Erdos195.Capstan
open Finset

def ramp (M i : ℕ) := 10^i*M

variable {p : Ranking} {K M : ℕ}

theorem ramp_start (M i : ℕ) : M ≤ ramp M i := by
  exact Nat.le_mul_of_pos_left M (Nat.pow_pos (by decide : 0 < 10))

theorem ramp_gap (a : 0 < M) {i j : ℕ} (e : i < j) : 9*ramp M i < ramp M j := by
  have h := Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide : 0 < 10) e)
  rw [Nat.pow_succ',Nat.mul_assoc] at h
  have := ramp_start M i
  change 10*ramp M i ≤ ramp M j at h
  omega

theorem ramp_disjoint (a : 0 < M) (L : ℕ) (g : ℕ → Finset ℕ)
    (box : ∀ n, g n ⊆ Icc n (9*n)) :
    (↑(range L) : Set ℕ).PairwiseDisjoint (fun i => g (ramp M i)) := by
  intro i _ j _ e
  apply disjoint_left.mpr
  intro u s t
  obtain ⟨l,r⟩ := mem_Icc.mp (box _ s)
  obtain ⟨v,w⟩ := mem_Icc.mp (box _ t)
  rcases lt_or_gt_of_ne e with h|h
  · have := ramp_gap a h
    omega
  have := ramp_gap a h
  omega

/-- A common set of middle sites must be charged afresh at every scale.
The other charges count *distinct* positions. -/
theorem accumulated (a : Function.Injective p) (b : FourFree p) (m : 0 < M)
    (z : 108*K ≤ M) (L T S : ℕ) :
    let U := (range L).biUnion fun i => baseLoss p (ramp M i) T
    let V := (range L).biUnion fun i => farLoss p (ramp M i) S
    L*K ≤ 36*U.card + L*(17*(markLoss p K T S).card) + 59*V.card := by
  have e := ramp_disjoint m L (fun n => baseLoss p n T) (by
    intro n x h
    obtain ⟨u,_⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨(mem_Icc.mp u).1,by have := (mem_Icc.mp u).2; omega⟩)
  have f := ramp_disjoint m L (fun n => farLoss p n S)
    (by intro n x h; exact (mem_filter.mp h).1)
  have h := sum_le_sum (s := range L) (fun i _ =>
    time a b (z.trans (ramp_start M i)) T S)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul] at h
  dsimp only
  rw [card_biUnion e,card_biUnion f,Nat.mul_left_comm L 17]
  exact h

/-- If the positive bands have been completed, then by the time the
negative middle shell is nearly all processed in a later window, many
different remote negative positions must have been processed too. -/
theorem exterior (a : Function.Injective p) (b : FourFree p) (m : 0 < M)
    (z : 108*K ≤ M) (L T S : ℕ)
    (lead : ∀ i < L, ∀ u, ramp M i ≤ u → u ≤ 6*ramp M i → p 0 < p u ∧ p u < T)
    (loss : 34*(markLoss p K T S).card ≤ K) :
    ∃ V : Finset ℕ, L*K ≤ 118*V.card ∧
      ∀ v ∈ V, p (-v) < S ∧ ∃ i < L, ramp M i ≤ v ∧ v ≤ 9*ramp M i := by
  let V := (range L).biUnion fun i => farLoss p (ramp M i) S
  have e : (range L).biUnion (fun i => baseLoss p (ramp M i) T) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    obtain ⟨i,u,v⟩ := mem_biUnion.mp h
    obtain ⟨r,w⟩ := mem_filter.mp v
    have := lead i (mem_range.mp u) x (mem_Icc.mp r).1 (mem_Icc.mp r).2
    omega
  have g : L*K ≤ 36*0 + L*(17*(markLoss p K T S).card) + 59*V.card := by
    simpa only [e,card_empty] using accumulated a b m z L T S
  have w := Nat.mul_le_mul_left L loss
  rw [Nat.mul_left_comm L 34] at w
  rw [Nat.mul_left_comm L 17] at g
  refine ⟨V,by omega,?_⟩
  intro v t
  obtain ⟨i,u,s⟩ := mem_biUnion.mp t
  obtain ⟨j,o⟩ := mem_filter.mp s
  exact ⟨o,i,mem_range.mp u,mem_Icc.mp j⟩

end Erdos195.Capstan
