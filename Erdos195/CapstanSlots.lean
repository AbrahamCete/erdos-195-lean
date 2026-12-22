import Erdos195.CapstanBudget

/-!
# Multiplicities at a deleted base, mark or mirror

These bounds count changes to the rank hypotheses, not deletions
from the ranked domain or from the internal four-avoidance test.
-/

namespace Erdos195.Capstan
open Finset

def slotBills (y c w x : ℕ) : Finset ℕ :=
  (Icc 1 w).image (fun i => (x/c - 2*y/9) / i)

theorem slotCost (y c w x : ℕ) : (slotBills y c w x).card ≤ w :=
  card_image_le.trans (by rw [Nat.card_Icc]; omega)

theorem slotPay {y c w k i : ℕ} (a : 0 < c) (l : 1 ≤ i) (h : i ≤ w) :
    k ∈ slotBills y c w (c*spot y k i) := by
  apply mem_image.mpr
  refine ⟨i,mem_Icc.mpr ⟨l,h⟩,?_⟩
  rw [Nat.mul_div_cancel_left _ a,spot,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ l]

def baseBills (y x : ℕ) : Finset ℕ :=
  (slotBills y 2 9 x ∪ slotBills y 3 9 x) ∪
  (slotBills y 4 9 x ∪ slotBills y 6 9 x)

theorem baseCost (y x : ℕ) : (baseBills y x).card ≤ 36 := by
  have b (c d : ℕ) : (slotBills y c 9 x ∪ slotBills y d 9 x).card ≤ 18 :=
    (card_union_le _ _).trans (Nat.add_le_add (slotCost _ _ _ _) (slotCost _ _ _ _))
  exact (card_union_le _ _).trans (Nat.add_le_add (b 2 3) (b 4 6))

theorem basePay {y c k i : ℕ} (v : c = 2 ∨ c = 3) (l : 1 ≤ i) (w : i ≤ 9) :
    k ∈ baseBills y (c*spot y k i) ∧ k ∈ baseBills y (2*(c*spot y k i)) := by
  rcases v with rfl|rfl <;> rw [← Nat.mul_assoc]
  · exact ⟨mem_union_left _ (mem_union_left _ (slotPay (by decide) l w)),
      mem_union_right _ (mem_union_left _ (slotPay (by decide) l w))⟩
  exact ⟨mem_union_left _ (mem_union_right _ (slotPay (by decide) l w)),
    mem_union_right _ (mem_union_right _ (slotPay (by decide) l w))⟩

def farBills (y x : ℕ) : Finset ℕ :=
  (Icc 1 9).image (fun i => (x + 2*((2*y)%9) - y)/(18*i)) ∪
  (slotBills y 2 25 x ∪ slotBills y 3 25 x)

theorem farCost (y x : ℕ) : (farBills y x).card ≤ 59 := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le (card_union_le _ _)).trans
  exact (Nat.add_le_add (show (Icc 1 (9:ℕ)).card ≤ 9 by rw [Nat.card_Icc]) (Nat.add_le_add
    (slotCost _ _ _ _) (slotCost _ _ _ _)) : _ ≤ 9 + (25+25))

theorem farLift {y f k i : ℕ} (l : 1 ≤ i) (w : i ≤ 9)
    (e : f+(2*y)%9 = 9*(i*k)) : k ∈ farBills y (y+2*f) := by
  apply mem_union_left
  refine mem_image.mpr ⟨i,mem_Icc.mpr ⟨l,w⟩,?_⟩
  rw [show y+2*f +2*((2*y)%9)-y = 18*(i*k) by omega,← Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by omega)]

theorem farRow {y c k i h : ℕ} (v : c = 2 ∨ c = 3) (l : 1 ≤ i) (w : i ≤ 9)
    (g : h ≤ 4) :
    k ∈ farBills y (c*spot y k i + 2*(2*(c*(h*k)))) := by
  rw [show c*spot y k i + 2*(2*(c*(h*k))) = c*spot y k (i+4*h) by
        unfold spot
        rw [Nat.add_mul, Nat.mul_assoc 4]
        ring]
  apply mem_union_right
  rcases v with rfl|rfl
  · exact mem_union_left _ (slotPay (by decide) (by omega) (by omega))
  exact mem_union_right _ (slotPay (by decide) (by omega) (by omega))

theorem totalCost (S : Finset ℕ) (b : ℕ → Finset ℕ) {m : ℕ}
    (h : ∀ x, (b x).card ≤ m) : (S.biUnion b).card ≤ m*S.card := by
  apply card_biUnion_le.trans
  rw [Nat.mul_comm]
  exact (sum_le_sum (fun x _ => h x)).trans_eq (sum_const_nat (fun _ _ => rfl))

end Erdos195.Capstan
