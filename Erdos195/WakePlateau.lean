import Erdos195.WakeFleet

/-!
# Simultaneous distribution plateaux

The entire empirical distribution, not just the fraction before a chosen
deadline, changes little on one of the proposed intervals. Both the schedule
of intervals and all the cutoffs may be chosen after the clocks are given.
-/

namespace Erdos195.Wake
open Tide Finset

def Flat (P : Finset Ranking) (ε : ℝ) (l u : ℕ) :=
  ∀ p ∈ P, ∀ T a b : ℕ, l ≤ a → a ≤ b → b ≤ u →
    |Outward.density p T (2^a) - Outward.density p T (2^b)| < ε

variable {P : Finset Ranking} {ε : ℝ} {s N : ℕ} {v : ℕ → ℕ}

theorem paid_plateau (h : ∀ p ∈ P, Function.Injective p ∧ RayFree p)
    (hs : 0 < s) (hv : Monotone v) (ha : s+s+18 ≤ v 0) (hb : v N ≤ 2^s)
    (hc : ∑ p ∈ P, energy p s < N*ε) : ∃ i < N, Flat P ε (v i) (v (i+1)) := by
  let f (i : ℕ) (p : Ranking) := ∑ k ∈ Ico (v i) (v (i+1)), price p s s k
  have hh (i : ℕ) (p : Ranking) : 0 ≤ f i p :=
    sum_nonneg (fun _ _ => price_nonneg ..)
  have he (p : Ranking) : ∑ j ∈ range N, f j p ≤ energy p s := by
    have := path p hv 0 N s
    simp only [zero_add] at this
    exact this.le.trans (part p ha hb)
  have hw : ∃ i < N, ∑ p ∈ P, f i p < ε := by
    by_contra! hbad
    have hl := sum_le_sum (s := range N) fun i hi => hbad i (mem_range.mp hi)
    rw [sum_const,card_range,nsmul_eq_mul,sum_comm] at hl
    exact hc.not_ge (hl.trans (sum_le_sum (fun p _ => he p)))
  obtain ⟨i,hi,hu⟩ := hw
  refine ⟨i,hi,?_⟩
  intro p hp T a b l m u
  have h₀ := (ha.trans (hv (Nat.zero_le i))).trans l
  have h₁ := u.trans ((hv hi).trans hb)
  refine lt_of_le_of_lt (travel (h p hp).1 (h p hp).2 hs h₀ m h₁ T) ?_
  apply lt_of_le_of_lt _ hu
  refine le_trans ?_ (single_le_sum (f := f i) (fun p _ => hh i p) hp)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => price_nonneg ..)
  intro k hk
  obtain ⟨hk,ht⟩ := mem_Ico.mp hk
  exact mem_Ico.mpr ⟨l.trans hk,ht.trans_le u⟩

/-- Boundedly many simultaneous intervals suffice, uniformly in the epoch.
Without a rich clock, their endpoints can be chosen adversarially. -/
theorem plateau (P : Finset Ranking)
    (h : ∀ p ∈ P, Function.Injective p ∧ RayFree p ∧ ¬ Rich p) (hε : 0 < ε) :
    ∃ N A : ℕ, ∀ s ≥ A, ∀ v : ℕ → ℕ, Monotone v → s+s+18 ≤ v 0 → v N ≤ 2^s →
      ∃ i < N, Flat P ε (v i) (v (i+1)) := by
  obtain ⟨B,A,hA⟩ := common P
    (fun p hp => calm (h _ hp).1 (h _ hp).2.1 (h _ hp).2.2)
  obtain ⟨N,hN⟩ := exists_nat_gt ((P.card:ℝ)*ceiling B/ε)
  rw [div_lt_iff₀ hε] at hN
  refine ⟨N,A+1,?_⟩
  intro s hs v hv hl hr
  apply paid_plateau (fun p hp => ⟨(h p hp).1,(h p hp).2.1⟩) (by omega) hv hl hr
  have := sum_le_card_nsmul P (fun p => energy p s) (ceiling B)
    (fun p hp => hA p hp s (by omega))
  rw [nsmul_eq_mul] at this
  exact this.trans_lt hN

end Erdos195.Wake
