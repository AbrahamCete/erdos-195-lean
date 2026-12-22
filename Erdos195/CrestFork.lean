import Erdos195.CrestResidue

/-! # A two-row loss can fork only at a represented residue -/

namespace Erdos195.Crest
open Erdos195.Gale Erdos195.Squall Finset

def early (p : Ranking) (T a n : ℕ) := (Ico a (a+n)).filter fun x : ℕ => p x < T

/-- Count the early sites in one residue. -/
def census (p : Ranking) (T a n d c : ℕ) := #(seen (early p T a n) d c)

def Falls (p : Ranking) (T a n d c : ℕ) :=
  census p T (a+n) n d c + 1 < census p T a n d c

/-- A residue can split into two losing children only on an erasure. -/
def Charged (p : Ranking) (T a n D : ℕ) (E : Finset ℕ) :=
  ∀ d c : ℕ, D ∣ d → 0 < d → d < n →
    Falls p T a n (d*2) c → Falls p T a n (d*2) (c+d) → 0 < #(seen E d c)

variable {p : Ranking} {T a n d c D : ℕ} {E : Finset ℕ}

theorem census.cap (p : Ranking) (T a n d c : ℕ) :
    census p T a n d c ≤ #(seen (Ico a (a+n)) d c) := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,v⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,v⟩

theorem Falls.pair (w : Falls p T a n d c) (hd : 0 < d) :
    (∃ x : ℕ, a ≤ x ∧ x < a+n ∧ x%d=c%d ∧ p x < T) ∧
    (∃ y : ℕ, a+n ≤ y ∧ y < a+n+n ∧ y%d=c%d ∧ T ≤ p y) := by
  unfold Falls at w
  constructor
  · have h : 0 < census p T a n d c := by omega
    obtain ⟨x,hx⟩ := card_pos.mp h
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    exact ⟨x,(mem_Ico.mp u).1,(mem_Ico.mp u).2,e,v⟩
  by_contra! h
  have sub : seen (Ico (a+n) (a+n+n)) d c ⊆ seen (early p T (a+n) n) d c := by
    intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨u,h _ (mem_Ico.mp u).1 (mem_Ico.mp u).2 v⟩,v⟩
  exact (not_lt_of_ge ((census.cap p T a n d c).trans
    ((almost hd (Nat.le_add_right ..)).trans (Nat.add_le_add_right (card_le_card sub) 1)))) w

theorem census.split (p : Ranking) (T a n c : ℕ) (hd : 0 < d) :
    census p T a n d c = census p T a n (d*2) c + census p T a n (d*2) (c+d) :=
  seen_add _ c hd

theorem census.row (p : Ranking) (T a n : ℕ) (hd : 0 < d) :
    count (tick p blank T) a n = ∑ c ∈ range d, census p T a n d c := by
  have h : count (tick p blank T) a n = #(early p T a n) := by
    unfold count early
    have eq := sum_Ico_eq_sum_range (tick p blank T) a (a+n)
    rw [Nat.add_sub_cancel_left] at eq
    rw [←eq]
    simp [tick,blank,sum_boole]
  rw [h,card_eq_sum_card_fiberwise (s := early p T a n) (f := fun x => x%d) (t := range d)
    (fun x _ => mem_range.mpr (Nat.mod_lt x hd))]
  exact sum_congr rfl fun c hc => by rw [census,seen,Nat.mod_eq_of_lt (mem_range.mp hc)]

end Erdos195.Crest
