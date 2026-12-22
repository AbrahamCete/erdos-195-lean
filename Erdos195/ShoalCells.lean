import Erdos195.ShoalMint

/-! # The binary partition of an arbitrary list of exceptions

For splitting it is convenient to count *all* the absolute tags up
to a resolution, even those written before a cell was formed.
-/

namespace Erdos195.Shoal
open Finset

def inside (B : Tags) (k : ℕ) (r : ℤ) : Tags := fun i => cell (B i) k r

def transpose (B : Tags) : Tags := fun i => (B i).image Neg.neg

theorem cell_sub (S : Finset ℤ) (k : ℕ) (r z : ℤ) :
    cell S (k+1) (2^k*z+r) ⊆ cell S k r := by
  intro t ht
  obtain ⟨hb,w,he⟩ := mem_filter.mp ht
  rw [pow_succ] at he
  exact mem_filter.mpr ⟨hb,2*w+z,by linarith⟩

theorem cell_split (S : Finset ℤ) (k : ℕ) (r z : ℤ) :
    (cell S (k+1) (2^k*z+r)).card+(cell S (k+1) (2^k*(1-z)+r)).card ≤
    (cell S k r).card := by
  have hd : Disjoint (cell S (k+1) (2^k*z+r)) (cell S (k+1) (2^k*(1-z)+r)) := by
    refine disjoint_left.mpr fun t ht hu => ?_
    obtain ⟨_,i,hi⟩ := mem_filter.mp ht
    obtain ⟨_,j,hj⟩ := mem_filter.mp hu
    rw [pow_succ] at hi hj
    have := mul_left_cancel₀ (by positivity : (2:ℤ)^k ≠ 0)
      (by linarith : 2^k*(2*i+z) = 2^k*(2*j+1-z))
    omega
  rw [←card_union_of_disjoint hd]
  exact card_le_card (union_subset (cell_sub _ _ _ _) (cell_sub _ _ _ _))

theorem inside_split (B : Tags) (k : ℕ) (r z : ℤ) (i : ℕ) :
    volume (inside B (k+1) (2^k*z+r)) i + volume (inside B (k+1) (2^k*(1-z)+r)) i ≤
      volume (inside B k r) i := by
  unfold volume
  rw [←sum_add_distrib]
  exact sum_le_sum fun _ _ => cell_split _ _ _ _

theorem inside_bound (B : Tags) (k : ℕ) (r : ℤ) (i : ℕ) :
    volume (inside B k r) i ≤ volume B i :=
  sum_le_sum fun _ _ => card_filter_le _ _

theorem shade_bound (B : Tags) (k : ℕ) (r : ℤ) (i : ℕ) :
    volume (shade B k r) i ≤ volume (inside B k r) (i+k) := by
  unfold volume
  rw [show i+k+1=k+(i+1) by omega,sum_range_add (fun j => (inside B k r j).card) k (i+1)]
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact sum_le_sum fun _ _ => card_image_le

theorem inside_transpose (B : Tags) (k : ℕ) (r : ℤ) (i : ℕ) :
    volume (inside (transpose B) k r) i = volume (inside B k (-r)) i := by
  refine sum_congr rfl fun j _ => ?_
  unfold inside cell transpose
  simp only [filter_image,card_image_of_injective _ neg_injective]
  congr 1
  apply filter_congr
  intro t _
  rw [show -t-r=-(t- -r) by ring,dvd_neg]

theorem load_transpose (Γ : ℕ → ℕ) (B : Tags) :
    loadAt Γ (transpose B) = loadAt Γ B := by
  funext i
  simp [loadAt,volume,transpose,card_image_of_injective _ neg_injective]

end Erdos195.Shoal
