import Erdos195.SpanMass

/-! # Counting whole classes of lanes -/

namespace Erdos195.Span
open Finset

def cell (m d a : ℤ) := (row m).filter fun x => x%d = a%d

/-- All occupied classes are complete. -/
def Whole (m d : ℤ) (A : Bits) : Prop := ∀ x ∈ A, cell m d x ⊆ A

variable {p : Clock} {m n d e r a b x y : ℤ} {A B : Bits}

@[simp] theorem mem_cell : x ∈ cell m d a ↔ x ∈ row m ∧ x%d = a%d := mem_filter

theorem cell_sub (m d a : ℤ) : cell m d a ⊆ row m := filter_subset _ _

theorem cell_eq (he : a%d = b%d) : cell m d a = cell m d b := by
  ext x; rw [mem_cell,mem_cell,he]

theorem cell_map (hd : 0 < d) (hr : 0 ≤ r) (hr' : r < d) (hm : m = d*e)
    (hx : x ∈ row e) : d*x+r ∈ cell m d r := by
  obtain ⟨hl,hu⟩ := mem_row.mp hx
  have := mul_nonneg hd.le hl
  have he := mul_le_mul_of_nonneg_left (show x+1 ≤ e by omega) hd.le
  rw [mul_add,mul_one] at he
  rw [mem_cell,mem_row,add_comm (d*x),Int.add_mul_emod_self_left]
  omega

theorem cell_pull (hd : 0 < d) (hr : 0 ≤ r) (hr' : r < d) (hm : m = d*e)
    (hx : x ∈ cell m d r) : ∃ t ∈ row e, d*t+r = x := by
  obtain ⟨hy,hc⟩ := mem_cell.mp hx
  obtain ⟨hl,hu⟩ := mem_row.mp hy
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp (show r ≡ x [ZMOD d] from hc.symm)
  refine ⟨t,mem_row.mpr ⟨?_,?_⟩,by omega⟩
  · by_contra! h
    have := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) hd.le
    rw [mul_neg_one] at this
    omega
  · by_contra! h
    have := mul_le_mul_of_nonneg_left h hd.le
    omega

theorem cell_wt (hd : 0 < d) (he : 0 ≤ e) (hm : m = d*e) (a : ℤ) :
    wt (cell m d a) = e := by
  have hr := Int.emod_nonneg a hd.ne'
  have hr' := Int.emod_lt_of_pos a hd
  rw [← cell_eq (m := m) (Int.emod_emod a d)]
  have hc : #(row e) = #(cell m d (a%d)) := by
    refine card_bij (fun x _ => d*x+a%d) (fun x hx => cell_map hd hr hr' hm hx)
      (fun x _ y _ h => mul_left_cancel₀ hd.ne' (add_right_cancel h)) ?_
    intro x hx
    obtain ⟨t,ht,ht'⟩ := cell_pull hd hr hr' hm hx
    exact ⟨t,ht,ht'⟩
  rw [← wt_row he]
  exact congrArg Nat.cast hc.symm

theorem Whole.refine (h : Whole m d A) (he : d ∣ e) : Whole m e A := by
  intro x hx y hy
  obtain ⟨h₁,h₂⟩ := mem_cell.mp hy
  exact h _ hx (mem_cell.mpr ⟨h₁,Int.ModEq.of_dvd he h₂⟩)

theorem Whole.diff (h : Whole m d A) (g : Whole m d B) (s : A ⊆ row m) : Whole m d (A \ B) := by
  intro x hx y hy
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
  obtain ⟨h₁,h₂⟩ := mem_cell.mp hy
  refine mem_sdiff.mpr ⟨h x ha hy,fun he => hb ?_⟩
  exact g y he (mem_cell.mpr ⟨s ha,h₂.symm⟩)

theorem whole_cell (m d a : ℤ) : Whole m d (cell m d a) := by
  intro x hx y hy
  exact mem_cell.mpr ⟨(mem_cell.mp hy).1,(mem_cell.mp hy).2.trans (mem_cell.mp hx).2⟩

theorem Whole.dvd (h : Whole m d A) (s : A ⊆ row m) (hd : 0 < d) (he : 0 < e)
    (hm : m = d*e) : e ∣ wt A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hz : 0 < wt A
    · obtain ⟨x,hx⟩ := wt_exists hz
      have ha := h x hx
      have hw := cell_wt hd he.le hm x
      have hu : A \ cell m d x ⊂ A := by
        refine ⟨sdiff_subset,fun ha => ?_⟩
        exact (mem_sdiff.mp (ha hx)).2 (mem_cell.mpr ⟨s hx,rfl⟩)
      have hj := ih _ hu (h.diff (whole_cell _ _ _) s) (sdiff_subset.trans s)
      rw [wt_diff ha,hw] at hj
      simpa using Int.dvd_add hj (dvd_refl e)
    · rw [wt_zero (le_of_not_gt hz),wt_empty]
      exact dvd_zero _

theorem Whole.class_of_size (h : Whole m d A) (hd : 0 < d)
    (he : 0 < e) (hm : m = d*e) (ha : wt A = e) : ∃ x, A = cell m d x := by
  obtain ⟨x,hx⟩ := wt_exists (ha.symm ▸ he : 0 < wt A)
  exact ⟨x,(wt_eq (h _ hx) (by rw [ha,cell_wt hd he.le hm])).symm⟩

theorem Whole.fill_except (s : A ⊆ row m) (hd : 0 < d) (he : 0 < e)
    (hm : m = d*e) (ha : e ∣ wt A)
    (hs : ∀ x ∈ A, x%d ≠ a%d → cell m d x ⊆ A) : Whole m d A := by
  let C := cell m d a
  have hh : Whole m d (A \ C) := by
    intro x hx y hy
    obtain ⟨ha',hc⟩ := mem_sdiff.mp hx
    have hu : x%d ≠ a%d := fun e => hc (mem_cell.mpr ⟨s ha',e⟩)
    exact mem_sdiff.mpr ⟨hs x ha' hu hy,fun g =>
      hu ((mem_cell.mp hy).2.symm.trans (mem_cell.mp g).2)⟩
  have ht := hh.dvd (sdiff_subset.trans s) hd he hm
  intro x hx
  by_cases hu : x%d = a%d
  · have hl : A \ C ⊆ A := sdiff_subset
    have hw : A \ (A \ C) ⊆ C := by
      intro i hi
      obtain ⟨hi',hi''⟩ := mem_sdiff.mp hi
      by_contra hn
      exact hi'' (mem_sdiff.mpr ⟨hi',hn⟩)
    have hw' : x ∈ A \ (A \ C) :=
      mem_sdiff.mpr ⟨hx,fun v => (mem_sdiff.mp v).2 (mem_cell.mpr ⟨s hx,hu⟩)⟩
    have hpos : 0 < wt (A \ (A \ C)) := by
      have := Finset.card_pos.mpr (show (A \ (A \ C)).Nonempty from ⟨x,hw'⟩)
      unfold wt; omega
    have hv := Int.le_of_dvd hpos (show e ∣ wt (A \ (A \ C)) by
      rw [wt_diff hl]; exact Int.dvd_sub ha ht)
    have hq : wt C ≤ wt (A \ (A \ C)) := (cell_wt hd he.le hm a).le.trans hv
    rw [cell_eq (m := m) hu,← show _ = cell m d a from wt_eq hw hq]
    exact sdiff_subset
  · exact hs x hx hu

end Erdos195.Span
