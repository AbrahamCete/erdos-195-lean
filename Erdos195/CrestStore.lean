import Erdos195.CrestDip
import Erdos195.StraitMesh

/-! # Independent bundles of short triples indexed by rough meshes -/

namespace Erdos195.Crest
open Erdos195.Gale Erdos195.Squall Finset

open Erdos195.Strait

/-- Mesh divisibility with a common upper bound on the multiplier. -/
structure Store (R : Finset Tile) (D U s : ℕ) : Prop where
  admits : Serves R D s
  bound : ∀ a ∈ R, 0 < a.2 ∧ a.2 ≤ U*D

variable {R : Finset Tile} {D U s : ℕ} {E W : Finset ℕ}

/-- Only meshes that meet a forbidden step in the operating range are lost. -/
def spoiled (D U : ℕ) (W : Finset ℕ) :=
  (W ∩ Icc 1 (U*D)).biUnion fun t => (rough D U).filter fun d => d ∣ t

def live (D U : ℕ) (W : Finset ℕ) := rough D U \ spoiled D U W

theorem losses (D U : ℕ) (W : Finset ℕ) :
    #(rough D U) ≤ #(live D U W) + #W := by
  have b : #(spoiled D U W) ≤ W.card := by
    refine card_biUnion_le.trans ?_
    have e : ∑ _t ∈ W ∩ Icc 1 (U*D), 1 ≤ W.card := by
      simpa using card_le_card (inter_subset_left (s₁ := W) (s₂ := Icc 1 (U*D)))
    refine le_trans (sum_le_sum ?_) e
    intro t ht
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_inter.mp ht).2
    exact card_le_one.mpr fun d hd e he =>
      unique (mem_filter.mp hd).1 (mem_filter.mp he).1 hl hu
        (mem_filter.mp hd).2 (mem_filter.mp he).2
  unfold live
  have := card_sdiff_add_card_inter (rough D U) (spoiled D U W)
  have := (card_le_card (inter_subset_right (s₁ := rough D U))).trans b
  omega

theorem Store.safe (h : Store R D U s) {d : ℕ} {a : Tile}
    (hd : d ∈ live D U W) (ha : a ∈ R) (hv : d ∣ a.2) : a.2 ∉ W := by
  intro hw
  obtain ⟨hl,hu⟩ := h.bound a ha
  obtain ⟨hd,hx⟩ := mem_sdiff.mp hd
  exact hx (mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨hw,mem_Icc.mpr ⟨hl,hu⟩⟩,
    mem_filter.mpr ⟨hd,hv⟩⟩)

theorem Store.volume (h : Store R D U s) (W : Finset ℕ) :
    #(live D U W)*(s+1) ≤ #{a ∈ R | a.2 ∉ W} := by
  let V := fun d : ℕ => R.filter fun a => d ∣ a.2
  have sep : (live D U W : Set ℕ).PairwiseDisjoint V := by
    intro d hd e he ne
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨ha,hv⟩ := mem_filter.mp ha
    obtain ⟨hl,hu⟩ := h.bound a ha
    exact ne (unique (mem_sdiff.mp hd).1 (mem_sdiff.mp he).1 hl hu hv (mem_filter.mp hb).2)
  calc
    _ = ∑ _d ∈ live D U W, (s+1) := by simp
    _ ≤ ∑ d ∈ live D U W, #(V d) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨lo,hi⟩ := band (mem_sdiff.mp hd).1
      obtain ⟨S,hs,hc,_,hv⟩ := h.admits.at_mesh d lo hi
      exact Nat.le_trans hc (card_le_card fun a ha => mem_filter.mpr ⟨hs ha,hv a ha⟩)
    _ = #((live D U W).biUnion V) := (card_biUnion sep).symm
    _ ≤ _ := by
      refine card_le_card fun a ha => ?_
      obtain ⟨d,hd,hv⟩ := mem_biUnion.mp ha
      obtain ⟨ha,hv⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨ha,h.safe hd ha hv⟩

end Erdos195.Crest
