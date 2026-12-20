import Erdos195.MirrorLinear

/-!
# An elementary lower bound for missed reflections

Peel nested L-shaped strips from a rectangular table of values 2b−a.
On the row and column through the two least coordinates, every value
is different. No residue or order assumptions are needed here.
-/

open Finset

namespace Erdos195.Strip

def table (A B T : Finset ℤ) :=
  (A ×ˢ B).filter fun z => 2*z.2-z.1 ∉ T

variable {A B T : Finset ℤ} {k : ℕ} {a b : ℤ}

theorem mem_table : (a,b) ∈ table A B T ↔ a ∈ A ∧ b ∈ B ∧ 2*b-a ∉ T := by
  simp only [table,mem_filter,mem_product,and_assoc]

private theorem boundary {x y : ℤ} (hx : x ∈ A) (hy : y ∈ B)
    (hl : ∀ a ∈ A, x ≤ a) (hr : ∀ b ∈ B, y ≤ b) (T : Finset ℤ) :
    #(table (A.erase x) (B.erase y) T)+#A+#B ≤ #(table A B T)+#T+1 := by
  let G := A ×ˢ B
  let I := A.erase x ×ˢ B.erase y
  let P := table A B T
  let Q := table (A.erase x) (B.erase y) T
  have sub : I ⊆ G := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨mem_of_mem_erase h1,mem_of_mem_erase h2⟩
  have prop {u v : ℤ} (h : (u,v) ∈ (G \ I) \ P) :
      x ≤ u ∧ y ≤ v ∧ (u = x ∨ v = y) ∧ 2*v-u ∈ T := by
    obtain ⟨h,hp⟩ := mem_sdiff.mp h
    obtain ⟨hg,hi⟩ := mem_sdiff.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp hg
    refine ⟨hl _ hu,hr _ hv,?_,of_not_not fun h => hp (mem_table.mpr ⟨hu,hv,h⟩)⟩
    by_contra! h
    exact hi (mem_product.mpr ⟨mem_erase.mpr ⟨h.1,hu⟩,mem_erase.mpr ⟨h.2,hv⟩⟩)
  have hc : #((G \ I) \ P) ≤ #T := by
    apply card_le_card_of_injOn (fun z => 2*z.2-z.1)
    · rintro ⟨u,v⟩ h
      exact (prop h).2.2.2
    · rintro ⟨u,v⟩ h ⟨s,t⟩ h' he
      change 2*v-u = 2*t-s at he
      have := prop h
      have := prop h'
      exact Prod.ext (by change u = s;omega) (by change v = t;omega)
  have sub' : Q ⊆ P := by
    rintro ⟨u,v⟩ h
    obtain ⟨hu,hv,ht⟩ := mem_table.mp h
    exact mem_table.mpr ⟨mem_of_mem_erase hu,mem_of_mem_erase hv,ht⟩
  have cost : G \ I ⊆ ((G \ I) \ P) ∪ (P \ Q) := by
    intro z hz
    by_cases h : z ∈ P
    · apply mem_union_right
      exact mem_sdiff.mpr ⟨h,fun hq => (mem_sdiff.mp hz).2 (mem_filter.mp hq).1⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
  have hh := (card_le_card cost).trans (card_union_le _ _)
  have hrim : #(G \ I)+1 = #A+#B := by
    have hg := card_sdiff_add_card_eq_card sub
    change #(G \ I)+#(A.erase x ×ˢ B.erase y) = #(A ×ˢ B) at hg
    rw [card_product,card_product] at hg
    have ha := card_erase_add_one hx
    have hb := card_erase_add_one hy
    rw [← ha,← hb] at hg ⊢
    nlinarith only [hg]
  have := card_sdiff_add_card_eq_card sub'
  change #Q+#A+#B ≤ #P+#T+1
  omega

/-- At least k·(|A|+|B|−|T|−k) pairs escape T, whenever both sides
have size at least k. The natural-number statement avoids subtraction. -/
theorem layers (ha : k ≤ #A) (hb : k ≤ #B) (T : Finset ℤ) :
    k*(#A+#B) ≤ #(table A B T)+k*(#T+k) := by
  induction k generalizing A B with
  | zero => simp
  | succ k ih =>
    obtain ⟨x,hx,hmin⟩ := exists_min_image A id (card_pos.mp (by omega))
    obtain ⟨y,hy,hmin'⟩ := exists_min_image B id (card_pos.mp (by omega))
    have hh := boundary hx hy hmin hmin' T
    have hlo := card_erase_add_one hx
    have hhi := card_erase_add_one hy
    have h := ih (A := A.erase x) (B := B.erase y) (by omega) (by omega)
    rw [← hlo,← hhi] at hh ⊢
    nlinarith only [hh,h]

end Erdos195.Strip
