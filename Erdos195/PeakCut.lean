import Erdos195.PeakCross

/-! # The unbalanced split and the cross-parity deficit -/

open Finset

namespace Erdos195.Peak

variable {p : Ranking} {r s : ℤ}

private theorem sub_deficit (p : Ranking) (W : Finset ℤ) (r : ℤ) :
    deficit p (lane W 1 r) ⊆ deficit p W := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy,hp,hn⟩ := mem_deficit.mp h
  obtain ⟨hx1,hx2⟩ := mem_lane.mp hx
  refine mem_deficit.mpr ⟨hx1,(mem_lane.mp hy).1,hp,?_⟩
  rintro ⟨hz,he⟩
  exact hn ⟨mem_lane.mpr ⟨hz,by rw [bit_one] at hx2 ⊢;omega⟩,he⟩

theorem lower (p : Ranking) (W : Finset ℤ) (h : Flip r s) :
    #(deficit p (lane W 1 r))+#(deficit p (lane W 1 s)) ≤ #(deficit p W) := by
  have hd : Disjoint (deficit p (lane W 1 r)) (deficit p (lane W 1 s)) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ hr hs
    exact disjoint_left.mp (lane_disjoint h W 1) (mem_deficit.mp hr).1 (mem_deficit.mp hs).1
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (sub_deficit _ _ _) (sub_deficit _ _ _))

theorem cross_lower (hp : Function.Injective p) (W : Finset ℤ) (h : Flip r s) :
    #(deficit p (lane W 1 r))+#(deficit p (lane W 1 s))+#(lane W 1 r)*#(lane W 1 s) ≤
      #(deficit p W)+#(across p W r s)+#(across p W s r) := by
  have hW := account hp W
  have hh := lane_sum h W 1
  rw [← hh] at hW
  have h1 := account hp (lane W 1 r)
  have h2 := account hp (lane W 1 s)
  nlinarith only [h1,h2,hW,split_paid p W h]

private theorem small_side {a b n : ℕ} (h : ¬ Balanced a b) (he : a+b = n) :
    20*a ≤ 7*n ∨ 20*b ≤ 7*n := by
  unfold Balanced at h
  omega

theorem charged (hp : Function.Injective p) (W : Finset ℤ) (h : Flip r s)
    (hu : 13*#(lane W 1 s) ≤ 7*#(lane W 1 r))
    (hv : ¬ Balanced #(lane (lane W 1 r) 2 0) #(lane (lane W 1 r) 2 1)) :
    90*(#(deficit p (lane W 1 r))+#(deficit p (lane W 1 s)))+
      2*#(lane W 1 r)*#(lane W 1 s) ≤ 90*#(deficit p W) := by
  have hA : 10*#(across p W r s) ≤ 7*#(lane W 1 r)*#(lane W 1 s) := by
    rcases small_side hv (lane_sum flip01 _ _) with h0 | h1
    · nlinarith only [across_one p W h (i := 0) (Or.inl rfl),
        Nat.mul_le_mul_right (#(lane W 1 s)) h0]
    · nlinarith only [across_one p W h (i := 1) (Or.inr rfl),
        Nat.mul_le_mul_right (#(lane W 1 s)) h1]
  nlinarith only [cross_lower hp W h,hA,across_two p W h.symm,
    Nat.mul_le_mul_right (#(lane W 1 s)) hu,
    Nat.zero_le (#(lane W 1 r)*#(lane W 1 s))]

end Erdos195.Peak
