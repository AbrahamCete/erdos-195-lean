import Erdos195.SwellCross

/-! # From cell traversal times to a gain bound at all thresholds -/

namespace Erdos195.Swell
open Span Finset

def Pace (p : Clock) (m L : ℤ) := ∀ i j t r : ℤ, r ∈ row Q → 0 ≤ i → i ≤ j →
  Swap p m t i j r → L+pad ≤ j-i

variable {p : Clock} {m i j l a b x y r t L : ℤ} {F A B : Bits}

theorem Pure.except (w : Pure m Q A) : ∃ a : ℤ, ∀ b, Partial m Q A b → b%Q = a := by
  by_cases h : ∃ r, Partial m Q A r
  · obtain ⟨r,h⟩ := h
    exact ⟨_,fun b hb => w b r hb h⟩
  exact ⟨0,fun b hb => (h ⟨b,hb⟩).elim⟩

theorem cells (hm : m = Q*l) (hl : 0 < l) (hA : Pure m Q A) (hB : Pure m Q B)
    (hs : B ⊆ row m) :
    ∃ F ⊆ row Q, (∀ r ∈ F, (∀ x ∈ cell m Q r, x ∉ A) ∧ cell m Q r ⊆ B) ∧
      wt (B \ A) ≤ (wt F+2)*l := by
  obtain ⟨a,ha⟩ := hA.except
  obtain ⟨b,hb⟩ := hB.except
  let G := (B \ A).image (fun x => x%Q)
  let F := G \ {a,b}
  have hq : 0 < Q := by decide
  have hh : G ⊆ row Q := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact mem_row.mpr ⟨Int.emod_nonneg _ hq.ne',Int.emod_lt_of_pos _ hq⟩
  have h₀ : wt G ≤ wt F + 2 := by
    have hg : G ⊆ F ∪ {a,b} := by
      intro i hi
      by_cases he : i ∈ ({a,b} : Bits)
      · exact mem_union_right _ he
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,he⟩)
    have : wt {a,b} ≤ 2 := by
      have := card_insert_le a ({b} : Bits)
      rw [card_singleton] at this
      unfold wt;omega
    exact (wt_mono hg).trans ((wt_union _ _).trans (by omega))
  refine ⟨F,sdiff_subset.trans hh,?_,?_⟩
  · intro r hr
    obtain ⟨hg,hg'⟩ := mem_sdiff.mp hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    obtain ⟨hx',hx''⟩ := mem_sdiff.mp hx
    have hx : x ∈ cell m Q (x%Q) := mem_cell.mpr ⟨hs hx',(Int.emod_emod _ _).symm⟩
    constructor
    · intro z hz h
      have he := ha _ ⟨⟨z,hz,h⟩,x,hx,hx''⟩
      simp only [Int.emod_emod] at he
      exact hg' (by simp [he])
    · intro z hz
      by_contra hn
      have he := hb _ ⟨⟨x,hx,hx'⟩,z,hz,hn⟩
      simp only [Int.emod_emod] at he
      exact hg' (by simp [he])
  have hg : B \ A ⊆ G.biUnion (cell m Q) := by
    intro x hx
    exact mem_biUnion.mpr ⟨x%Q,mem_image_of_mem _ hx,mem_cell.mpr
      ⟨hs (mem_sdiff.mp hx).1,(Int.emod_emod _ _).symm⟩⟩
  have hu : wt (G.biUnion (cell m Q)) ≤ ∑ r ∈ G, wt (cell m Q r) := by
    unfold wt; rw [←Nat.cast_sum];exact_mod_cast card_biUnion_le
  simp only [cell_wt hq hl.le hm,sum_const,nsmul_eq_mul] at hu
  exact (wt_mono hg).trans (hu.trans (mul_le_mul_of_nonneg_right h₀ hl.le))

theorem Pace.slope (w : Pace p m L) (g : Clear p m) (hm : m = Q*l)
    (hl : 0 < l) (hp : 0 < L) (hi : 0 ≤ i) (hj : i ≤ j)
    (h₁ : Pure m Q (early p m i t)) (h₂ : Pure m Q (early p m j t)) :
    gain p m i j t * L ≤ (j-i+2*L)*l := by
  obtain ⟨F,hs,hc,he⟩ := cells hm hl h₁ h₂ (early_sub _ _ _ _)
  obtain ⟨u,v,hv,h⟩ := g.bill (t := t) hm hi hj hs hc
  have hh : (∑ _ ∈ F, L) ≤ j-i := by
    refine le_trans (sum_le_sum fun r hr => ?_) h
    obtain ⟨a,b,_,s⟩ := hv _ hr
    have := w _ _ _ _ (hs hr) (hi.trans a) b s
    omega
  rw [sum_const,nsmul_eq_mul] at hh
  refine (mul_le_mul_of_nonneg_right he hp.le).trans ?_
  rw [mul_right_comm,add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold wt;omega) hl.le

end Erdos195.Swell
