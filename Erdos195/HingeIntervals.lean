import Erdos195.HingeSample

/-!
# An exclusion principle for moving intervals

The old and new intervals need not be concentric or even nested. A single
set of defects may cover the errors of both approximations. The two
boundaries use disjoint parts of this error budget.
-/

namespace Erdos195.Hinge

def Approx (p : Ranking) (m : ℕ) (a A : ℤ) (S : Finset ℤ) : Prop :=
  ∀ x, x ∉ S → (p x < m ↔ a ≤ x ∧ x < A)

variable {a b A B t : ℤ} {m n : ℕ} {S : Finset ℤ} {p : Ranking}

theorem left_price (hi : Function.Injective p) (hf : FourFree p)
    (hm : Approx p m a A S) (hn : Approx p n b B S)
    (ht : a + 24*((a-b+1)/2) ≤ t) (hA : t ≤ A) (hB : t ≤ B) :
    a-b ≤ 2*((S.filter fun x => x < t).card:ℤ)+1 := by
  let T := (S.filter fun x => x < t).image fun x => a-1-x
  have bound : T.card ≤ (S.filter fun x => x < t).card := Finset.card_image_le
  have cost : a-b ≤ 2*(T.card:ℤ)+1 := by
    apply charges (m := m) (n := n) (affine_inj hi (a-1) (show (-1:ℤ) ≠ 0 by decide))
      (affine_fourFree hf _ _) T
    intro z hz hT
    have hu : a-1+(-1)*z < t := by omega
    have hs : a-1+(-1)*z ∉ S := by
      exact fun he => hT <| Finset.mem_image.mpr
        ⟨_, Finset.mem_filter.mpr ⟨he, hu⟩, by omega⟩
    have h₁ := hm _ hs
    have h₂ := hn _ hs
    unfold Match
    dsimp
    omega
  omega

theorem right_price (hi : Function.Injective p) (hf : FourFree p)
    (hm : Approx p m a A S) (hn : Approx p n b B S)
    (ht : t + 24*((B-A+1)/2) ≤ A) (ha : a ≤ t) (hb : b ≤ t) :
    B-A ≤ 2*((S.filter fun x => ¬ x < t).card:ℤ)+1 := by
  let T := (S.filter fun x => ¬ x < t).image fun x => x-A
  have bound : T.card ≤ (S.filter fun x => ¬ x < t).card := Finset.card_image_le
  have cost : B-A ≤ 2*(T.card:ℤ)+1 := by
    apply charges (m := m) (n := n) (affine_inj hi A (show (1:ℤ) ≠ 0 by decide))
      (affine_fourFree hf _ _) T
    intro z hz hT
    have hu : ¬ A+1*z < t := by omega
    have hs : A+1*z ∉ S := by
      exact fun he => hT <| Finset.mem_image.mpr
        ⟨_, Finset.mem_filter.mpr ⟨he, hu⟩, by omega⟩
    have h₁ := hm _ hs
    have h₂ := hn _ hs
    unfold Match
    dsimp
    omega
  omega

/-- If two cut predictions are both good, nestedness of the actual
cuts prevents the endpoints from moving far inward. -/
theorem approximate_nesting (hm : Approx p m a A S) (hn : Approx p n b B S)
    (ho : m ≤ n) (h : (S.card:ℤ) < A-a) : b ≤ a+S.card ∧ A ≤ B+S.card := by
  have inS (x : ℤ) (hx : a ≤ x ∧ x < A) (hy : ¬ (b ≤ x ∧ x < B)) : x ∈ S := by
    by_contra he
    exact hy ((hn x he).mp (((hm x he).mpr hx).trans_le ho))
  constructor
  · by_contra he
    have sub : Finset.Icc a (a+S.card) ⊆ S := by
      intro x hx
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hx
      exact inS _ (by omega) (by omega)
    have := Finset.card_le_card sub
    rw [Int.card_Icc] at this
    omega
  · by_contra he
    have sub : Finset.Icc (A-1-S.card) (A-1) ⊆ S := by
      intro x hx
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hx
      exact inS _ (by omega) (by omega)
    have := Finset.card_le_card sub
    rw [Int.card_Icc] at this
    omega

/-- Even arbitrary changes in interval position and in the exceptional
set cannot defeat the linear cost of a short boundary transition. -/
theorem instability (hi : Function.Injective p) (hf : FourFree p)
    (hm : Approx p m a A S) (hn : Approx p n b B S) (ho : m ≤ n)
    (hw : 24*((B-b)-(A-a)) ≤ A-a) :
    (B-b)-(A-a) ≤ 2*(S.card:ℤ)+2 := by
  by_contra he
  obtain ⟨hu,hv⟩ := approximate_nesting hm hn ho (by omega)
  let t := max b (max a (a+24*((a-b+1)/2)))
  have ht : a+24*((a-b+1)/2) ≤ t ∧ a ≤ t ∧ b ≤ t ∧ t ≤ A ∧ t ≤ B ∧
      t+24*((B-A+1)/2) ≤ A := by
    unfold t
    omega
  obtain ⟨ht,ha,hb,hA,hB,ht'⟩ := ht
  have h₁ := left_price hi hf hm hn ht hA hB
  have h₂ := right_price hi hf hm hn ht' ha hb
  have := Finset.card_filter_add_card_filter_not (s := S) (fun x => x < t)
  omega

/-- At two exact interval cuts either end moving at least two points
must advance by more than thrice the entire earlier length. -/
theorem interval_jump (hi : Function.Injective p) (hf : FourFree p)
    (hm : Approx p m a A ∅) (hn : Approx p n b B ∅) (ho : m ≤ n)
    (hw : 1024 ≤ A-a) :
    (a-b ≤ 1 ∨ 3*(A-a) < a-b) ∧ (B-A ≤ 1 ∨ 3*(A-a) < B-A) := by
  obtain ⟨hu,hv⟩ := approximate_nesting hm hn ho (by simp; omega)
  simp at hu hv
  constructor
  · refine or_iff_not_imp_left.mpr fun h => ?_
    apply jump (m := m) (n := n) (affine_inj hi (a-1) (show (-1:ℤ) ≠ 0 by decide))
      (affine_fourFree hf _ _) hw (by omega)
    intro z hz
    have h₁ := hm (a-1+(-1)*z) (by simp)
    have h₂ := hn (a-1+(-1)*z) (by simp)
    unfold Match
    dsimp
    omega
  · refine or_iff_not_imp_left.mpr fun h => ?_
    apply jump (m := m) (n := n) (affine_inj hi A (show (1:ℤ) ≠ 0 by decide))
      (affine_fourFree hf _ _) hw (by omega)
    intro z hz
    have h₁ := hm (A+1*z) (by simp)
    have h₂ := hn (A+1*z) (by simp)
    unfold Match
    dsimp
    omega

end Erdos195.Hinge
