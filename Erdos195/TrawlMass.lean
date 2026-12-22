import Erdos195.TrawlScale

/-!
# Quadratic demand or a precisely located reverse shot

All counts are of actual pairs of sites. In particular no bounded
spacing, density or regularity condition is imposed on the old anchors.
-/

namespace Erdos195.Trawl
open Erdos195.RayMerge Erdos195.Ferry Finset

/-- Distinct targets on the opposite ray. -/
noncomputable def arrows (B A : Ray) (N j : ℕ) : Finset ℕ := by
  classical
  exact (Icc N (1280*N)).filter fun x => x+j+1 ≤ 1280*N ∧ Push B A j x

variable {A B : Ray} {N j x K : ℕ} {S : Finset ℕ}

theorem mem_arrows :
    x ∈ arrows B A N j ↔ N ≤ x ∧ x+j+1 ≤ 1280*N ∧ Push B A j x := by
  classical
  simp only [arrows,mem_filter,mem_Icc]
  grind

/-- A rank cut with no further anchors at distance N or beyond. -/
structure Inside (B : Ray) (S : Finset ℕ) (N : ℕ) : Prop where
  bound : ∀ j ∈ S, j < N
  earlier : ∀ j ∈ S, ∀ y, N ≤ y → B j < B y

/-- Only need to exclude shots from the announced spatial band. -/
def Safe (A : Ray) (S : Finset ℕ) (N : ℕ) : Prop :=
  ∀ j ∈ S, ∀ x, N ≤ x → x+j+1 ≤ 1280*N → ¬ Shot A x j

/-- The full degree profile, including the single possible exception at K = 0. -/
def Profile (B A : Ray) (S : Finset ℕ) (N : ℕ) : Prop :=
  ∀ K : ℕ, (S.filter fun j => (arrows B A N j).card ≤ K).card ≤ max 1 (144*K)

theorem profile (a : Function.Injective A) (b : Inside B S N) (s : Safe A S N) :
    Profile B A S N := by
  intro K
  let F := S.filter fun j => (arrows B A N j).card ≤ K
  by_cases e : F.Nonempty
  · obtain ⟨i,m⟩ := e
    have p := b.bound _ (mem_filter.mp m).1
    obtain ⟨k,c,d⟩ := select (N := N) (by omega)
    have h : ∀ j ∈ F, j < 2^k :=
      fun j g => (b.bound _ (mem_filter.mp g).1).trans_le c
    have u (j) (g : j ∈ F) : (sites A (2^k) j).card ≤ K := by
      obtain ⟨w,z⟩ := mem_filter.mp g
      apply le_trans _ z
      apply card_le_card
      intro x t
      obtain ⟨l,r,v⟩ := mem_sites.mp t
      have n := c.trans l
      have y : x+j+1 ≤ 1280*N := by omega
      exact mem_arrows.mpr ⟨n,y,b.earlier _ w _ (by omega),v.resolve_left (s _ w _ n y)⟩
    exact (sparse a k h u).elim (fun l => l.trans (le_max_left ..))
      (fun r => r.trans (le_max_right ..))
  change F.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp e,card_empty]
  exact Nat.zero_le _

/-- Number of DISTINCT mixed 2+2 demands; all have their source in S. -/
noncomputable def mass (B A : Ray) (S : Finset ℕ) (N : ℕ) : ℕ :=
  ∑ j ∈ S, (arrows B A N j).card

theorem Profile.quadratic (p : Profile B A S N) (m : 2 ≤ S.card) :
    S.card ^ 2 ≤ 576 * mass B A S N := by
  let K := S.card / 288
  let G := S.filter fun j => ¬ (arrows B A N j).card ≤ K
  have g : S.card ≤ 2*G.card := by
    have f := card_filter_add_card_filter_not (s := S) (fun j => (arrows B A N j).card ≤ K)
    have b := p K
    have : 144*K ≤ S.card/2 := by unfold K; omega
    change S.card ≤ 2*(S.filter fun j => ¬ (arrows B A N j).card ≤ K).card
    omega
  have e : G.card * (K+1) ≤ mass B A S N := by
    have e₁ : G.card * (K+1) ≤ ∑ j ∈ G, (arrows B A N j).card := by
      rw [← sum_const_nat (s := G) (f := fun _ => K+1) (fun _ _ => rfl)]
      exact sum_le_sum fun _ w => Nat.succ_le_of_lt (lt_of_not_ge (mem_filter.mp w).2)
    exact e₁.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have k : S.card ≤ 288*(K+1) := by unfold K; omega
  rw [sq]
  apply le_trans (Nat.mul_le_mul g k)
  rw [Nat.mul_mul_mul_comm, show 2*288 = 576 by decide]
  exact Nat.mul_le_mul_left 576 e

/-- If the profile fails, the shot starts at a low-degree anchor. -/
theorem deficient (a : Function.Injective A) (b : Inside B S N)
    (d : max 1 (144*K) < (S.filter fun j => (arrows B A N j).card ≤ K).card) :
    ∃ j ∈ S, (arrows B A N j).card ≤ K ∧
      ∃ x, N ≤ x ∧ x+j+1 ≤ 1280*N ∧ Shot A x j := by
  by_contra! h
  let F := S.filter fun j => (arrows B A N j).card ≤ K
  have sub : F ⊆ S := filter_subset _ _
  have s : Inside B F N :=
    ⟨fun _ g => b.bound _ (sub g),fun _ g => b.earlier _ (sub g)⟩
  have safe : Safe A F N :=
    fun _ g => h _ (sub g) (mem_filter.mp g).2
  have c := profile a s safe K
  change F.card > _ at d
  exact d.not_ge ((card_le_card (s := F) (fun _ e => mem_filter.mpr
    ⟨e,(mem_filter.mp e).2⟩)).trans c)

end Erdos195.Trawl
