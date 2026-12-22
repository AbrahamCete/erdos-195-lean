import Erdos195.CapstanRow
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting distinct sites in a fixed strip

The maximizer does not depend on the multiplier. Reversing the
seventeen possible formulae bounds the number of multipliers a single
defective site can absorb.
-/

namespace Erdos195.Capstan
open Erdos195.RayMerge Finset

def bills (y f : ℕ) : Finset ℕ :=
  (Icc 1 9).image (fun i => (f+(2*y)%9)/(9*i)) ∪
  ((Icc 1 4).image (fun i => f/(4*i)) ∪ (Icc 1 4).image (fun i => f/(6*i)))

theorem bills_limit (y f : ℕ) : (bills y f).card ≤ 17 := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_image_le) (card_union_le _ _)).trans
  apply (Nat.add_le_add_left (Nat.add_le_add card_image_le card_image_le) _).trans
  rw [Nat.card_Icc, Nat.card_Icc]

variable {q : Ray} {n y f k K L : ℕ}

theorem Test.pay (e : Test y k f) : k ∈ bills y f := by
  rcases e with ⟨i,a,b,h⟩ | ⟨i,a,b,h⟩
  · exact mem_union_left _ (mem_image.mpr ⟨i,mem_Icc.mpr ⟨a,b⟩,by
      rw [h,← Nat.mul_assoc,Nat.mul_div_cancel_left _ (by omega)]⟩)
  apply mem_union_right
  rcases h with h|h
  · exact mem_union_left _ (mem_image.mpr ⟨i,mem_Icc.mpr ⟨a,b⟩,by
      rw [h,← Nat.mul_assoc,Nat.mul_div_cancel_left _ (by omega)]⟩)
  exact mem_union_right _ (mem_image.mpr ⟨i,mem_Icc.mpr ⟨a,b⟩,by
    rw [h,← Nat.mul_assoc,Nat.mul_div_cancel_left _ (by omega)]⟩)

theorem Test.start (e : Test y k f) (p : 0 < k) : k ≤ f := by
  rcases e with ⟨i,a,_,h⟩ | ⟨i,a,_,h⟩ <;> have := Nat.mul_le_mul_right k a <;> omega

/-- Only probes at offsets greater than L are used. -/
theorem budget (s : Quiet q n) (t : Stop q n) (v : 54*K ≤ n)
    (F : Finset ℕ) (g : ∀ f, L < f → f ≤ 81*K → f ∉ F → Rise q n f) :
    K ≤ L + 17*F.card := by
  obtain ⟨y,a⟩ := peak q n
  have C : Icc (L+1) K ⊆ F.biUnion (bills y) := by
    intro k b
    obtain ⟨l,w⟩ := mem_Icc.mp b
    obtain ⟨f,e,u,j,z,r⟩ := a.fault (k := k) (by omega) (by omega) s t
    have m : f ∈ F := by
      by_contra x
      exact r.not_gt (g f (l.trans (e.start (by omega)))
        ((e.bounds (by omega)).2.trans (by omega)) x u j z)
    exact mem_biUnion.mpr ⟨_,m,e.pay⟩
  have h : (Icc (L+1) K).card ≤ F.card * 17 := by
    apply ((card_le_card C).trans card_biUnion_le).trans
    exact (sum_le_sum (fun f _ => bills_limit y f)).trans_eq (sum_const_nat (fun _ _ => rfl))
  rw [Nat.card_Icc] at h
  omega

end Erdos195.Capstan
