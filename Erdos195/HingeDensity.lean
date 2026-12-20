import Erdos195.HingeProfile

/-!
# A uniform weak-type bound for interval recurrence

For every finite time horizon N and every positive rational λ = u/v,
at most 25 N / λ indices j < N have j / (8 error(j) + 3) ≥ λ.
In particular, sublinear errors are attained only on a set of upper
asymptotic density zero. There is no assumption on the centres.
-/

namespace Erdos195.Hinge

variable {f : ℕ ≃ ℤ} {u v X N : ℕ} {S : Finset ℕ}

theorem slice (hf : ¬ HasMonotoneAP f 4) (hw : 24*N ≤ 25*X + 24)
    (hs : ∀ i ∈ S, X ≤ i ∧ i < N ∧ u * (8*error f i + 3) ≤ v*i) :
    u*S.card ≤ v*N := by
  by_cases hn : S.Nonempty
  · let i := S.min' hn
    let j := S.max' hn
    have hi : i ∈ S := S.min'_mem hn
    have hj : j ∈ S := S.max'_mem hn
    obtain ⟨hl,hu,ha⟩ := hs i hi
    obtain ⟨_,he,hb⟩ := hs j hj
    have hij : i ≤ j := S.min'_le j hj
    have hsub : S ⊆ Finset.Icc i j := fun z h =>
      Finset.mem_Icc.mpr ⟨S.min'_le z h, S.le_max' z h⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have h := transition hf hij (by omega)
    have hs' : 2*S.card ≤ (8*error f i+3)+(8*error f j+3) := by omega
    have h₁ := ha.trans (Nat.mul_le_mul_left v hu.le)
    have h₂ := hb.trans (Nat.mul_le_mul_left v he.le)
    have h₃ := Nat.mul_le_mul_left u hs'
    rw [Nat.mul_add, mul_left_comm u 2] at h₃
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, mul_zero]
  exact Nat.zero_le _

noncomputable def hits (f : ℕ ≃ ℤ) (u v N : ℕ) :=
  (Finset.range N).filter (fun j => u * (8*error f j+3) ≤ v*j)

/-- Exact, non-asymptotic bound, including the first time window. -/
theorem weak_type (hf : ¬ HasMonotoneAP f 4) (u v N : ℕ) :
    u * (hits f u v N).card ≤ 25*(v*N) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hz : N = 0
    · simp [hits, hz]
    let X := (24*N)/25
    let T := hits f u v N \ hits f u v X
    have hx : X < N := by unfold X; omega
    have hw : 24*N ≤ 25*X + 24 := by unfold X; omega
    have sub : hits f u v N ⊆ hits f u v X ∪ T := by
      intro i hi
      by_cases he : i ∈ hits f u v X
      · exact Finset.mem_union_left _ he
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, he⟩)
    have hcard := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have hslice : u * T.card ≤ v*N := by
      apply slice hf hw
      intro i hi
      obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hr,he⟩ := Finset.mem_filter.mp h₁
      refine ⟨?_,Finset.mem_range.mp hr,he⟩
      exact le_of_not_gt fun h => h₂ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, he⟩)
    have hmul := Nat.mul_le_mul_left u hcard
    rw [Nat.mul_add] at hmul
    have hrec := ih X hx
    have hcost := Nat.mul_le_mul_left v (show 25*X ≤ 24*N by unfold X; omega)
    rw [mul_left_comm v 25, mul_left_comm v 24] at hcost
    omega

/-- An arithmetic formulation of a nonnegative function being o(n). -/
def Negligible (F : ℕ → ℕ) : Prop :=
  ∀ D : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n → D*F n ≤ n

/-- Arbitrary sublinear tolerances, not assumed monotone. -/
theorem rare (hf : ¬ HasMonotoneAP f 4) {F : ℕ → ℕ} (hF : Negligible F) :
    Negligible fun N => ((Finset.range N).filter fun j => error f j ≤ F j).card := by
  intro D
  obtain ⟨M,hm⟩ := hF (800*D)
  let A := max M (300*D)
  refine ⟨2*(D*A), ?_⟩
  intro N hN
  have sub : ((Finset.range N).filter fun j => error f j ≤ F j) ⊆
      Finset.range A ∪ hits f (50*D) 1 N := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
    by_cases ha : j < A
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr ha)
    have hl : M ≤ j ∧ 300*D ≤ j := by unfold A at ha; omega
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h₁, ?_⟩)
    have h := (Nat.mul_le_mul_left (800*D) h₂).trans (hm j hl.1)
    rw [mul_assoc] at h
    rw [one_mul, mul_assoc, mul_add, mul_left_comm D 8, mul_comm D 3]
    omega
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at h
  have h' := Nat.mul_le_mul_left D h
  rw [mul_add] at h'
  have := weak_type hf (50*D) 1 N
  rw [one_mul, mul_assoc] at this
  dsimp
  omega

end Erdos195.Hinge
