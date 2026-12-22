import Erdos195.SwellBlock
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Charging an interval of transitions to a full traversal of a cell

A full traversal need not be monotone. Between its last empty and
first full rows, the cell is partial. Trim a fixed buffer: no two of
the remaining intervals intersect, since any overlap before trimming
of more than the buffer contains a regular row.
-/

namespace Erdos195.Swell
open Span Finset

def Clear (p : Clock) (m : ℤ) := ∀ a : ℤ, 0 ≤ a →
  ∃ i : ℤ, a ≤ i ∧ i ≤ a+rad ∧ Regular p m i

def Swap (p : Clock) (m t i j r : ℤ) :=
  (∀ x ∈ cell m Q r, x ∉ early p m i t) ∧ cell m Q r ⊆ early p m j t

def Spent (p : Clock) (m t i j r : ℤ) :=
  i ≤ j ∧ Swap p m t i j r ∧ ∀ z, i < z → z < j → Partial m Q (early p m z t) r

abbrev pad : ℤ := rad+1

variable {p : Clock} {m i j l a b x y r t : ℤ} {F : Bits}

theorem Swap.spent (h : Swap p m t a b r) (ha : a ≤ b) :
    ∃ i j : ℤ, a ≤ i ∧ j ≤ b ∧ Spent p m t i j r := by
  classical
  let full (k : ℤ) := cell m Q r ⊆ early p m k t
  let void (k : ℤ) := ∀ x ∈ cell m Q r, x ∉ early p m k t
  let A := (Icc a b).filter full
  obtain ⟨j,hj,hfirst⟩ := A.exists_min_image id
    ⟨b,mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,le_rfl⟩,h.2⟩⟩
  obtain ⟨hx,hf⟩ := mem_filter.mp hj
  obtain ⟨haj,hjb⟩ := mem_Icc.mp hx
  let B := (Icc a j).filter void
  obtain ⟨i,hi,hlast⟩ := B.exists_max_image id
    ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,haj⟩,h.1⟩⟩
  obtain ⟨hy,hv⟩ := mem_filter.mp hi
  obtain ⟨hai,hij⟩ := mem_Icc.mp hy
  refine ⟨i,j,hai,hjb,hij,⟨hv,hf⟩,fun z hz hz' => ⟨?_,?_⟩⟩
  · by_contra! h'
    have : z ≤ i := hlast _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h'⟩)
    omega
  · by_contra! h'
    have : j ≤ z := hfirst _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      fun x hx => h' x hx⟩)
    omega

theorem Clear.exclusive (w : Clear p m) (hm : m = Q*l)
    (hx : x ∈ row Q) (hy : y ∈ row Q) (hne : x ≠ y) (hi : 0 ≤ i)
    (u : Spent p m t i j x) (v : Spent p m t a b y) :
    Disjoint (Ico i (j-pad)) (Ico a (b-pad)) := by
  apply disjoint_left.mpr
  intro z hz hz'
  rw [mem_Ico] at hz hz'
  unfold pad at hz hz'
  obtain ⟨k,hk,hk',g⟩ := w (z+1) (by omega)
  have he := g.pure ⟨⟨40,by decide⟩,⟨_,hm⟩⟩ le_rfl t x y
    (u.2.2 k (by omega) (by omega)) (v.2.2 k (by omega) (by omega))
  rw [mem_row] at hx hy
  rw [Int.emod_eq_of_lt hx.1 hx.2, Int.emod_eq_of_lt hy.1 hy.2] at he
  exact hne he

/-- All complete crossings in a set of different cells can be charged
at once. Their individual lengths and their actual endpoints are retained. -/
theorem Clear.bill (w : Clear p m) (hm : m = Q*l)
    (ha : 0 ≤ a) (hb : a ≤ b) (hs : F ⊆ row Q)
    (hc : ∀ r ∈ F, Swap p m t a b r) :
    ∃ u v : ℤ → ℤ, (∀ r ∈ F, a ≤ u r ∧ u r ≤ v r ∧ v r ≤ b ∧ Swap p m t (u r) (v r) r) ∧
      ∑ r ∈ F, (v r-u r-pad) ≤ b-a := by
  classical
  have hh (r : ℤ) : ∃ i j : ℤ, r ∈ F → a ≤ i ∧ j ≤ b ∧ Spent p m t i j r := by
    by_cases h : r ∈ F
    · obtain ⟨i,j,H⟩ := (hc r h).spent hb
      exact ⟨i,j,fun _ => H⟩
    exact ⟨0,0,fun h' => (h h').elim⟩
  choose u v h using hh
  let f (r : ℤ) := Ico (u r) (v r-pad)
  have hd : (F : Set ℤ).PairwiseDisjoint f := by
    intro x hx y hy he
    exact w.exclusive hm (hs hx) (hs hy) he (ha.trans (h x hx).1) (h x hx).2.2 (h y hy).2.2
  have hl : F.biUnion f ⊆ Ico a b := by
    refine biUnion_subset.mpr fun x hx y hy => ?_
    have := (h x hx).1
    have := (h x hx).2.1
    rw [mem_Ico] at *
    unfold pad rad at hy
    omega
  refine ⟨u,v,fun r hr => ⟨(h r hr).1,(h r hr).2.2.1,(h r hr).2.1,(h r hr).2.2.2.1⟩,?_⟩
  have hw := wt_mono hl
  unfold wt at hw
  rw [card_biUnion hd,Int.card_Ico,Int.toNat_of_nonneg (by omega),Nat.cast_sum] at hw
  refine le_trans (sum_le_sum (fun r _ => ?_)) hw
  unfold f;rw [Int.card_Ico];omega

end Erdos195.Swell
