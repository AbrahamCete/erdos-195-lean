import Erdos195.StripTime

/-!
# A finite binary fork

For the child U of a dyadic class, reflection of an element of U
lands back in U exactly when the centre is in its parent. All statements
are restricted to a finite sample W; the reflected point may escape W.
-/

open Finset

namespace Erdos195.Strip

def piece (W : Finset ℤ) (d r : ℤ) := W.filter fun x => d ∣ x-r

def Node (W U V : Finset ℤ) : Prop :=
  ∀ a ∈ U, ∀ b ∈ W, 2*b-a ∈ W → (2*b-a ∈ U ↔ b ∈ U ∪ V)

structure Fork (W U V : Finset ℤ) : Prop where
  left : U ⊆ W
  right : V ⊆ W
  sep : Disjoint U V
  node : Node W U V
  other : Node W V U

variable {X Y W U V : Finset ℤ} {d r s x : ℤ}

theorem mem_piece : x ∈ piece W d r ↔ x ∈ W ∧ d ∣ x-r := mem_filter

theorem Fork.swap (h : Fork W U V) : Fork W V U :=
  ⟨h.right,h.left,h.sep.symm,h.other,h.node⟩

theorem Fork.closed (h : Fork W U V) (a : ℤ) (ha : a ∈ U) (b : ℤ) (hb : b ∈ U ∪ V)
    (hh : 2*b-a ∈ W) : 2*b-a ∈ U :=
  (h.node a ha b (union_subset h.left h.right hb) hh).mpr hb

theorem Fork.outer (h : Fork W U V) (a : ℤ) (ha : a ∈ W \ U) (b : ℤ) (hb : b ∈ U)
    (hh : 2*b-a ∈ W) : 2*b-a ∈ W \ U := by
  obtain ⟨ha1,ha2⟩ := mem_sdiff.mp ha
  apply mem_sdiff.mpr
  refine ⟨hh,fun hu => ha2 ?_⟩
  have he := h.closed _ hu b (mem_union_left _ hb) (by simpa using ha1)
  simpa using he

theorem Fork.far (h : Fork W U V) (a : ℤ) (ha : a ∈ U) (b : ℤ)
    (hb : b ∈ W \ (U ∪ V)) (hh : 2*b-a ∈ W) : 2*b-a ∈ W \ U := by
  obtain ⟨hw,hn⟩ := mem_sdiff.mp hb
  exact mem_sdiff.mpr ⟨hh,fun hu => hn ((h.node _ ha _ hw hh).mp hu)⟩

theorem branches (W : Finset ℤ) (d r : ℤ) :
    piece W (2*d) r ∪ piece W (2*d) (r+d) = piece W d r := by
  ext x
  simp only [mem_union,mem_piece]
  constructor
  · rintro (⟨hw,u,hu⟩|⟨hw,u,hu⟩)
    · exact ⟨hw,2*u,by rw [hu];ring⟩
    · exact ⟨hw,2*u+1,by nlinarith only [hu]⟩
  · rintro ⟨hw,u,hu⟩
    have split : u = 2*(u/2) ∨ u = 2*(u/2)+1 := by omega
    rcases split with h|h
    · rw [h] at hu
      exact Or.inl ⟨hw,u/2,by rw [hu];ring⟩
    · rw [h] at hu
      exact Or.inr ⟨hw,u/2,by nlinarith only [hu]⟩

private theorem same_node (hs : d ∣ s-r) (ha : 2*d ∣ x-s) (b : ℤ) :
    2*d ∣ 2*b-x-s ↔ d ∣ b-r := by
  have he : 2*b-x-s = 2*(b-s)-(x-s) := by ring
  rw [he]
  constructor
  · intro h
    have hd := dvd_add h ha
    rw [sub_add_cancel] at hd
    have hh : d ∣ b-s := by
      obtain ⟨k,hk⟩ := hd
      exact ⟨k,mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) (by rw [hk];ring)⟩
    simpa using dvd_add hh hs
  · intro h
    have hh : d ∣ b-s := by
      rw [show b-s = b-r-(s-r) by omega]
      exact dvd_sub h hs
    exact dvd_sub (mul_dvd_mul_left 2 hh) ha

theorem binary (W : Finset ℤ) (hd : 0 < d) (r : ℤ) :
    Fork W (piece W (2*d) r) (piece W (2*d) (r+d)) := by
  refine ⟨filter_subset _ _,filter_subset _ _,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro x h h'
    have hh := dvd_sub (mem_piece.mp h).2 (mem_piece.mp h').2
    rw [show x-r-(x-(r+d)) = d by omega] at hh
    have : 2*d ≤ d := Int.le_of_dvd hd hh
    omega
  · intro a ha b hb hc
    rw [branches,mem_piece,mem_piece,and_iff_right hc,and_iff_right hb]
    exact same_node (by simp) (mem_piece.mp ha).2 b
  · intro a ha b hb hc
    rw [union_comm,branches,mem_piece,mem_piece,and_iff_right hc,and_iff_right hb]
    exact same_node (by simp) (mem_piece.mp ha).2 b

end Erdos195.Strip
