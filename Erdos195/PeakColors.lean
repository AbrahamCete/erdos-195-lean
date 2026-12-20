import Erdos195.PeakPairs

/-! # The first two binary colours of a signed integer -/

open Finset

namespace Erdos195.Peak

def bit (d x : ℤ) := (x/d)%2
def lane (W : Finset ℤ) (d r : ℤ) := W.filter fun x => bit d x = r
def same (W : Finset ℤ) (d : ℤ) :=
  (distinct W).filter fun z => bit d z.1 = bit d z.2
def fine (W : Finset ℤ) :=
  same (lane W 1 0) 2 ∪ same (lane W 1 1) 2

def Flip (r s : ℤ) := (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0)

variable {S T W : Finset ℤ} {d r s x y : ℤ}

theorem bit_one (x : ℤ) : bit 1 x = x%2 := by simp [bit]

theorem Flip.symm (h : Flip r s) : Flip s r := by unfold Flip at *;omega
theorem Flip.ne (h : Flip r s) : r ≠ s := by unfold Flip at *;omega

theorem mem_lane : x ∈ lane W d r ↔ x ∈ W ∧ bit d x = r := mem_filter

theorem mem_same : (x,y) ∈ same W d ↔
    x ∈ W ∧ y ∈ W ∧ x ≠ y ∧ bit d x = bit d y := by
  simp only [same,mem_filter,mem_distinct,and_assoc]

theorem lane_union (h : Flip r s) (W : Finset ℤ) (d : ℤ) :
    lane W d r ∪ lane W d s = W := by
  ext x
  simp only [mem_union,mem_lane]
  have hx : bit d x = r ∨ bit d x = s := by unfold bit;unfold Flip at h;omega
  tauto

theorem lane_disjoint (h : Flip r s) (W : Finset ℤ) (d : ℤ) :
    Disjoint (lane W d r) (lane W d s) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact h.ne ((mem_lane.mp hx).2.symm.trans (mem_lane.mp hy).2)

theorem lane_sum (h : Flip r s) (W : Finset ℤ) (d : ℤ) :
    #(lane W d r)+#(lane W d s) = #W := by
  rw [← card_union_of_disjoint (lane_disjoint h W d),lane_union h]

theorem mono_lane (W : Finset ℤ) (d r : ℤ) : lane W d r ⊆ W :=
  filter_subset _ _

theorem flip01 : Flip 0 1 := Or.inl ⟨rfl,rfl⟩

theorem same_size (W : Finset ℤ) (d : ℤ) :
    #(same W d)+#W = #(lane W d 0)^2+#(lane W d 1)^2 := by
  have he : same W d = distinct (lane W d 0) ∪ distinct (lane W d 1) := by
    ext ⟨x,y⟩
    simp only [mem_same,mem_union,mem_distinct,mem_lane]
    constructor
    · rintro ⟨hx,hy,hne,he⟩
      rcases (show bit d x = 0 ∨ bit d x = 1 by unfold bit;omega) with hh | hh
      · exact Or.inl ⟨⟨hx,hh⟩,⟨hy,he.symm.trans hh⟩,hne⟩
      · exact Or.inr ⟨⟨hx,hh⟩,⟨hy,he.symm.trans hh⟩,hne⟩
    · rintro (h|h) <;> exact
        ⟨h.1.1,h.2.1.1,h.2.2,h.1.2.trans h.2.1.2.symm⟩
  have hd : Disjoint (distinct (lane W d 0)) (distinct (lane W d 1)) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    exact disjoint_left.mp (lane_disjoint flip01 W d) (mem_distinct.mp hx).1
      (mem_distinct.mp hy).1
  rw [he,card_union_of_disjoint hd]
  have := distinct_size (lane W d 0)
  have := distinct_size (lane W d 1)
  have := lane_sum flip01 W d
  omega

theorem second (W : Finset ℤ) : #W^2 ≤ 2*(#(same W 2)+#W) := by
  rw [same_size]
  have h := lane_sum flip01 W 2
  rw [← h] at *
  nlinarith [sq_nonneg ((#(lane W 2 0):ℤ)-#(lane W 2 1))]

theorem fine_size (W : Finset ℤ) :
    #(lane W 1 0)^2+#(lane W 1 1)^2 ≤ 2*(#(fine W)+#W) := by
  have hd : Disjoint (same (lane W 1 0) 2) (same (lane W 1 1) 2) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    exact disjoint_left.mp (lane_disjoint flip01 W 1) (mem_same.mp hx).1
      (mem_same.mp hy).1
  rw [fine,card_union_of_disjoint hd]
  have := second (lane W 1 0)
  have := second (lane W 1 1)
  have := lane_sum flip01 W 1
  omega

theorem fine_info (h : (x,y) ∈ fine W) :
    x ∈ W ∧ y ∈ W ∧ x ≠ y ∧ x%4 = y%4 := by
  simp only [fine,mem_union,mem_same,mem_lane,bit] at h
  rcases h with ⟨⟨hx,h1⟩,⟨hy,h2⟩,hne,hb⟩|⟨⟨hx,h1⟩,⟨hy,h2⟩,hne,hb⟩ <;>
    exact ⟨hx,hy,hne,by omega⟩

end Erdos195.Peak
