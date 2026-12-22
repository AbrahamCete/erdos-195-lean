import Erdos195.WharfTracks

/-! # A common deletion bound for inside and outside coincidences -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge


variable {S P : Finset Slot} {Y : Finset ℕ} {a c : ℕ}

def hits (Y : Finset ℕ) (b : Bool) (z : Slot) (P : Finset Slot) :=
  {y ∈ Y | track b z y ∈ P}

theorem hits_card (Y : Finset ℕ) (b : Bool) (z : Slot) (P : Finset Slot) :
    #(hits Y b z P) ≤ #P :=
  card_le_card_of_injOn _ (fun _ h => (mem_filter.mp h).2) (track_inj b z).injOn

def meet (Y : Finset ℕ) (b : Bool) (z z' : Slot) :=
  if z = z' then ∅ else {y ∈ Y | track b z y = track b z' y}

theorem meet_card (Y : Finset ℕ) (b : Bool) (z z' : Slot) :
    #(meet Y b z z') ≤ 1 := by
  by_cases a : z = z'
  · simp [meet,a]
  simpa [meet,a] using single_hit a b Y

theorem margin (b : Bool) (i : #S ≤ a) (j : #P ≤ c) (Y : Finset ℕ) :
    ∃ Z : Finset ℕ, #Z ≤ a*(c+a) ∧ ∀ y ∈ Y, y ∉ Z →
      Set.InjOn (fun z => track b z y) (S : Set Slot) ∧
      ∀ z ∈ S, track b z y ∉ P := by
  let W z := hits Y b z P ∪ S.biUnion (meet Y b z)
  have f : ∀ z ∈ S, #(W z) ≤ c+a := by
    intro z _
    have m := card_biUnion_le_card_mul S (meet Y b z) 1 (fun z' _ => meet_card Y b z z')
    exact (card_union_le _ _).trans (Nat.add_le_add ((hits_card _ _ _ _).trans j) (by omega))
  refine ⟨S.biUnion W,(card_biUnion_le_card_mul S W (c+a) f).trans
    (Nat.mul_le_mul_right _ i),fun y h e => ⟨?_,?_⟩⟩
  · intro z hz z' hz' q
    by_contra v
    exact e (mem_biUnion.mpr ⟨z,hz,mem_union_right _ (mem_biUnion.mpr ⟨z',hz',by
      simp only [meet,v,↓reduceIte]
      exact mem_filter.mpr ⟨h,q⟩⟩)⟩)
  intro z hz q
  exact e (mem_biUnion.mpr ⟨z,hz,mem_union_left _ (mem_filter.mpr ⟨h,q⟩)⟩)

end Erdos195.Wharf
