import Erdos195.StripWindow
import Erdos195.MirrorPacking

/-! # A concrete disjoint packing in every 2664n consecutive visits -/

open Finset

namespace Erdos195.Strip

open Mirror

variable {p : Ranking} {f : ℕ ≃ ℤ} {R : Finset ℤ} {O N q n : ℕ}

/-- Away from its centre, different ordered arms at a given centre
are disjoint. Thus each forbidden vertex disables at most one arm. -/
theorem hit_arms (hp : Function.Injective p) (h : Hits p O N R)
    {b : ℤ} (hb : b ∉ R) (ht : O ≤ p b) (hu : p b < O+N) :
    #(starts hp b) ≤ #R := by
  apply card_le_card_of_injOn (fun a => if a ∈ R then a else 2*b-a)
  · intro a ha
    obtain ⟨h1,h2⟩ := mem_starts.mp ha
    change (if a ∈ R then a else 2*b-a) ∈ R
    split
    · assumption
    · exact ((h a b ht hu h1 h2).resolve_left (by assumption)).resolve_left hb
  · intro a ha c hc he
    obtain ⟨h1,h2⟩ := mem_starts.mp ha
    obtain ⟨h3,h4⟩ := mem_starts.mp hc
    change (if a ∈ R then a else 2*b-a) = (if c ∈ R then c else 2*b-c) at he
    split_ifs at he
    · exact he
    · exact False.elim ((h1.trans h4).ne (congrArg p he))
    · exact False.elim ((h3.trans h2).ne (congrArg p he.symm))
    · omega

/-- A transversal must use at least q/24 vertices, even if it is
allowed to delete vertices visited before or after the window. -/
theorem price_window (h : Hits f.symm O N R) (hn : 37*q ≤ N) : q ≤ 24*#R := by
  let B := (block f O (37*q)).filter fun b => q ≤ 24*#(starts f.symm.injective b)
  by_cases hs : B ⊆ R
  · have := (dense f O q).trans (card_le_card hs)
    omega
  obtain ⟨b,hb,hb'⟩ := not_subset.mp hs
  obtain ⟨ht,hb⟩ := mem_filter.mp hb
  obtain ⟨ht1,ht2⟩ := mem_block.mp ht
  exact hb.trans (Nat.mul_le_mul_left _ (hit_arms f.symm.injective h hb' ht1 (by omega)))

/-- For *every* permutation of ℤ and every time origin. Only the
centres are constrained to lie in the time window. -/
theorem packing (f : ℕ ≃ ℤ) (O : ℕ) (hn : 2664*n ≤ N) :
    ∃ S : Finset (Finset ℤ), #S = n ∧ (↑S : Set (Finset ℤ)).PairwiseDisjoint id ∧
      ∀ T ∈ S, Triple f.symm O N T := by
  cases n with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n =>
    have h (Z : Finset ℤ) (hz : Hits f.symm O N Z) :
        #(∅ : Finset ℤ)+3*n < #Z := by
      have := price_window hz (q := 72*(n+1)) (by omega)
      rw [card_empty]
      omega
    obtain ⟨S,hs,hp,hh⟩ := greedy h
    exact ⟨S,hs,hp,fun T ht => (hh T ht).1⟩

end Erdos195.Strip
