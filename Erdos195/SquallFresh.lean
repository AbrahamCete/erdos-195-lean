import Erdos195.SquallReserve

/-! # Respect vertex deletions and step deletions simultaneously -/

namespace Erdos195.Squall
open Finset

variable {p : Ranking} {P D B k s m Q n : ℕ} {a : Tile} {E F W : Finset ℕ}
  {R S : Finset Tile}

theorem Serves.clean (v : Serves R D s) (hf : F.card ≤ s) :
    Serves (R.filter fun a => Disjoint (sites a) F) D 0 := by
  constructor
  intro d lo hi
  obtain ⟨V,hs,hh,hd,hv⟩ := v.at_mesh d lo hi
  have he : ∃ a ∈ V, Disjoint (sites a) F := by
    by_contra! h
    have meet (a) (ha : a ∈ V) := not_disjoint_iff.mp (h a ha)
    choose! f ht ht' using meet
    have bound : V.card ≤ F.card := by
      apply card_le_card_of_injOn f
      · intro a ha
        exact ht' a ha
      · intro a ha b hb eq
        by_contra ne
        exact disjoint_left.mp (hd ha hb ne) (ht a ha) (eq.symm ▸ ht b hb)
    omega
  obtain ⟨a,ha,hg⟩ := he
  refine ⟨{a},singleton_subset_iff.mpr (mem_filter.mpr ⟨hs ha,hg⟩),by simp,?_,?_⟩
  · simp
  · simpa using hv a ha

theorem Serves.fresh (v : Serves R D s) (h : Bounded R k) (hd : 0 < D)
    (hf : F.card ≤ s) (hw : k*W.card < D) :
    ∃ a ∈ R, Disjoint (sites a) F ∧ a.2 ∉ W := by
  have hg := (v.clean hf).steps (fun i hi => h i (mem_filter.mp hi).1) hd
  by_contra! bad
  apply (not_lt_of_ge (hg.trans (Nat.mul_le_mul_left k (card_le_card ?_))) hw)
  intro t ht
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
  exact bad a (mem_filter.mp ha).1 (mem_filter.mp ha).2

end Erdos195.Squall
