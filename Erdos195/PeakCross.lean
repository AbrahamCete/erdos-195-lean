import Erdos195.PeakBalance

/-!
# Cross-parity pairs consume opposite grandchildren

If x and its later centre y have different parity, 2y−x has the
parity of x but its second bit is opposite to that of x. Count with
either one small grandchild or both endpoint grandchildren.
-/

open Finset

namespace Erdos195.Peak

def across (p : Ranking) (W : Finset ℤ) (r s : ℤ) :=
  (paid p W).filter fun z => bit 1 z.1 = r ∧ bit 1 z.2 = s

variable {p : Ranking} {W : Finset ℤ} {r s x y i : ℤ}

private theorem info (h : Flip r s) (hxy : (x,y) ∈ across p W r s) :
    x ∈ lane W 1 r ∧ y ∈ lane W 1 s ∧ 2*y-x ∈ lane W 1 r ∧
      Flip (bit 2 x) (bit 2 (2*y-x)) := by
  obtain ⟨hh,hx,hy⟩ := mem_filter.mp hxy
  change bit 1 x = r at hx
  change bit 1 y = s at hy
  obtain ⟨hx',hy',_,hz,_⟩ := mem_paid.mp hh
  refine ⟨mem_lane.mpr ⟨hx',hx⟩,mem_lane.mpr ⟨hy',hy⟩,mem_lane.mpr ⟨hz,?_⟩,?_⟩
  · rw [bit_one] at hx ⊢
    omega
  · rw [bit_one] at hx hy
    unfold Flip at *
    unfold bit
    omega

theorem across_one (p : Ranking) (W : Finset ℤ) (h : Flip r s) (hi : i = 0 ∨ i = 1) :
    #(across p W r s) ≤ 2*#(lane (lane W 1 r) 2 i)*#(lane W 1 s) := by
  let G := lane (lane W 1 r) 2 i ×ˢ lane W 1 s
  let H := G.image fun z => (2*z.2-z.1,z.2)
  have sub : across p W r s ⊆ G ∪ H := by
    rintro ⟨x,y⟩ hh
    obtain ⟨hx,hy,hz,hb⟩ := info h hh
    by_cases hxi : bit 2 x = i
    · exact mem_union_left _ (mem_product.mpr ⟨mem_lane.mpr ⟨hx,hxi⟩,hy⟩)
    have hzi : bit 2 (2*y-x) = i := by unfold Flip at hb;omega
    exact mem_union_right _ (mem_image.mpr
      ⟨(2*y-x,y),mem_product.mpr ⟨mem_lane.mpr ⟨hz,hzi⟩,hy⟩,
        show (2*y-(2*y-x),y) = (x,y) by simp⟩)
  have hh := (card_le_card sub).trans (card_union_le _ _)
  have hi : #H ≤ #G := card_image_le
  have he : #G = #(lane (lane W 1 r) 2 i)*#(lane W 1 s) := card_product _ _
  rw [mul_assoc]
  omega

theorem across_two (p : Ranking) (W : Finset ℤ) (h : Flip r s) :
    2*#(across p W r s) ≤ #(lane W 1 r)^2 := by
  let A := lane (lane W 1 r) 2 0
  let B := lane (lane W 1 r) 2 1
  have hh : #(across p W r s) ≤ #(A ×ˢ B ∪ B ×ˢ A) := by
    apply card_le_card_of_injOn (fun z => (z.1,2*z.2-z.1))
    · rintro ⟨x,y⟩ hh
      obtain ⟨hx,_,hz,hb⟩ := info h hh
      rcases hb with ⟨h0,h1⟩|⟨h1,h0⟩
      · exact mem_union_left _ (mem_product.mpr
          ⟨mem_lane.mpr ⟨hx,h0⟩,mem_lane.mpr ⟨hz,h1⟩⟩)
      · exact mem_union_right _ (mem_product.mpr
          ⟨mem_lane.mpr ⟨hx,h1⟩,mem_lane.mpr ⟨hz,h0⟩⟩)
    · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ he
      change (x,2*y-x) = (u,2*v-u) at he
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      exact Prod.ext h1 (by change y = v;omega)
  have hsum : #A+#B = #(lane W 1 r) := lane_sum flip01 _ _
  have hb := hh.trans (card_union_le _ _)
  rw [card_product,card_product] at hb
  rw [← hsum]
  zify at hb ⊢
  nlinarith only [hb,sq_nonneg ((#A:ℤ)-#B)]

private theorem within (hxy : (x,y) ∈ paid p W)
    (hx : bit 1 x = r) (hy : bit 1 y = r) :
    (x,y) ∈ paid p (lane W 1 r) := by
  obtain ⟨hx',hy',hp,hz,hp'⟩ := mem_paid.mp hxy
  exact mem_paid.mpr ⟨mem_lane.mpr ⟨hx',hx⟩,mem_lane.mpr ⟨hy',hy⟩,hp,
    mem_lane.mpr ⟨hz,by rw [bit_one] at hx ⊢;omega⟩,hp'⟩

theorem split_paid (p : Ranking) (W : Finset ℤ) (h : Flip r s) :
    #(paid p W) ≤ #(paid p (lane W 1 r))+#(paid p (lane W 1 s))+
      #(across p W r s)+#(across p W s r) := by
  let A := paid p (lane W 1 r)
  let B := paid p (lane W 1 s)
  let G := across p W r s
  let H := across p W s r
  have sub : paid p W ⊆ A ∪ B ∪ G ∪ H := by
    rintro ⟨x,y⟩ hxy
    have either (x : ℤ) : bit 1 x = r ∨ bit 1 x = s := by
      unfold bit
      unfold Flip at h
      omega
    rcases either x with hx|hx <;> rcases either y with hy|hy
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (within hxy hx hy)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hxy,hx,hy⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hxy,hx,hy⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (within hxy hx hy)))
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le (A ∪ B) G
  have := card_union_le A B
  change #(paid p W) ≤ #A+#B+#G+#H
  omega

end Erdos195.Peak
