import Erdos195.HarbourMarker

/-! # Finite closure including all marker passages -/

namespace Erdos195.Harbour

open Sieve Ray

def Bounded (r : ℤ → ℤ → Prop) (S : Set ℤ) :=
  ∃ F : Set ℤ, F.Finite ∧ S ⊆ F ∧ ∀ x ∈ F, ∀ y, r y x → y ∈ F

variable {r : ℤ → ℤ → Prop} {S : Set ℤ}

private theorem glue (hs : S.Finite) (h : ∀ x ∈ S, Bounded r {x}) : Bounded r S := by
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.finite_empty,Set.Subset.rfl,by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨F,hF,hx,hf⟩ := h x (Set.mem_insert _ _)
    obtain ⟨G,hG,hg,hc⟩ := ih (fun y hy => h y (Set.mem_insert_of_mem _ hy))
    refine ⟨F ∪ G,hF.union hG,?_,?_⟩
    · rintro y (hy | hy)
      · exact .inl (hx hy)
      · exact .inr (hg hy)
    · rintro y (hy | hy) z hz
      · exact .inl (hf y hy z hz)
      · exact .inr (hc y hy z hz)

/-- Finite branching plus absence of an infinite descent. -/
theorem finite_closure (hw : WellFounded r) (hf : ∀ x, {y | r y x}.Finite)
    (hs : S.Finite) : Bounded r S := by
  apply glue hs
  suffices ∀ x, Bounded r {x} from fun x _ => this x
  intro x
  induction x using hw.induction with
  | h x ih =>
    obtain ⟨F,hF,hh,hc⟩ := glue (hf x) (fun y hy => ih y hy)
    refine ⟨insert x F,hF.insert _,Set.singleton_subset_iff.mpr (Set.mem_insert _ _),?_⟩
    rintro y (rfl | hy) z hz
    · exact Set.mem_insert_of_mem _ (hh hz)
    · exact Set.mem_insert_of_mem _ (hc _ hy _ hz)

def Box (M : ℕ) : Set ℤ := {x | x.natAbs ≤ M}

theorem finite_box (M : ℕ) : (Box M).Finite :=
  (Set.finite_Icc (-(M:ℤ)) M).subset fun x hx =>
    Set.mem_Icc.mpr (by change x.natAbs ≤ M at hx; omega)

/-- There is no cost in the reciprocal test for closing every split
below a fixed threshold, or every passage past any of finitely many
markers. The latter can involve arbitrarily deep splits. -/
theorem close {D : Set ℕ} {u : ℕ → ℕ} (hd : Free D u) (hm : Monotone u)
    (e : Preference) {A : Set ℤ} (hf : A.Finite) (L M : ℕ) (hs : S.Finite) :
    Bounded (Request D u e A L M) S := by
  refine finite_closure (wellFounded hd hm e hf L M) ?_ hs
  intro x
  apply (finite_box (2*x.natAbs+M)).subset
  rintro y ⟨_,_,_,hy,_⟩
  exact hy

/-- Using all levels, the width is simply 2 to the negative precision. -/
theorem free_iff (u : ℕ → ℕ) :
    Free Set.univ u ↔ ¬ Summable fun t => 1 / (2:ℝ)^(u t) := by
  simp [Free,fee,mask]

end Erdos195.Harbour
