import Erdos195.SpanBoard

/-! # Signed cardinalities of finite rows -/

namespace Erdos195.Span
open Finset

abbrev Bits := Finset ℤ

def wt (A : Bits) : ℤ := A.card

def row (m : ℤ) := Ico 0 m

def early (p : Clock) (m i t : ℤ) := (row m).filter fun x => p (i*m+x) < t

def gain (p : Clock) (m i j t : ℤ) := wt (early p m j t \ early p m i t)

variable {A B C : Bits} {p : Clock} {m i j t x : ℤ}

theorem wt_nonneg (A : Bits) : 0 ≤ wt A := by unfold wt; omega

@[simp] theorem wt_empty : wt ∅ = 0 := by simp [wt]

@[simp] theorem mem_row : x ∈ row m ↔ 0 ≤ x ∧ x < m := mem_Ico

@[simp] theorem mem_early : x ∈ early p m i t ↔ x ∈ row m ∧ p (i*m+x) < t := mem_filter

theorem mem_new (hx : x ∈ row m) : x ∉ early p m i t ↔ t ≤ p (i*m+x) := by
  rw [mem_early,and_iff_right hx,not_lt]

theorem early_sub (p : Clock) (m i t : ℤ) : early p m i t ⊆ row m := filter_subset _ _

theorem wt_row (hm : 0 ≤ m) : wt (row m) = m := by
  simp [wt,row,Int.card_Ico,Int.toNat_of_nonneg hm]

theorem wt_mono (h : A ⊆ B) : wt A ≤ wt B := by unfold wt; exact_mod_cast card_le_card h

theorem wt_eq (h : A ⊆ B) (g : wt B ≤ wt A) : A = B :=
  eq_of_subset_of_card_le h (by unfold wt at g; exact_mod_cast g)

theorem wt_union (A B : Bits) : wt (A ∪ B) ≤ wt A + wt B := by
  unfold wt
  exact_mod_cast card_union_le A B

theorem wt_diff (h : A ⊆ B) : wt (B \ A) = wt B - wt A := by
  have := card_sdiff_add_card_eq_card h
  unfold wt; omega

theorem wt_shift (A B : Bits) : wt (A \ B) + wt B = wt (B \ A) + wt A := by
  have := card_sdiff_add_card_inter A B
  have h := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h
  unfold wt; omega

theorem wt_inc (A B : Bits) : wt B - wt A ≤ wt (B \ A) := by
  have := wt_shift A B
  have := wt_nonneg (A \ B)
  omega

theorem wt_jump (A B C : Bits) : wt (C \ A) ≤ wt (B \ A) + wt (C \ B) := by
  refine (wt_mono ?_).trans (wt_union _ _)
  intro x hx
  obtain ⟨hc,ha⟩ := mem_sdiff.mp hx
  by_cases hb : x ∈ B
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hb,ha⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hc,hb⟩)

theorem wt_exists (h : 0 < wt A) : ∃ x, x ∈ A :=
  card_pos.mp (by unfold wt at h; omega)

theorem wt_map {f : ℤ → ℤ} (h : Function.Injective f) (g : ∀ x ∈ A, f x ∈ B) :
    wt A ≤ wt B := by
  have := card_le_card_of_injOn f (s := A) (t := B) (fun _ hx => g _ hx) h.injOn
  unfold wt; exact_mod_cast this

theorem wt_small (h : ∀ x ∈ A, ∀ y ∈ A, x = y) : wt A ≤ 1 := by
  have := card_le_one.mpr h
  unfold wt; omega

theorem wt_full (s : A ⊆ row m) (hm : 0 < m) (h : m ≤ wt A) : A = row m :=
  wt_eq s ((wt_row hm.le).le.trans h)

theorem wt_zero (h : wt A ≤ 0) : A = ∅ := by
  unfold wt at h
  exact card_eq_zero.mp (by omega)

theorem wt_find (h : wt (A \ B) < wt A) : ∃ x ∈ A, x ∈ B := by
  by_contra! h'
  have hu : A ⊆ A \ B := fun x hx => mem_sdiff.mpr ⟨hx,h' x hx⟩
  exact not_lt.mpr (wt_mono hu) h

end Erdos195.Span
