import Erdos195.SwellSpike

/-! # A common offset avoiding all seams in the sample -/

namespace Erdos195.Swell
open Erdos195.Span Finset

private abbrev choices := row (2^60)

private theorem valid {a : ℤ} (ha : a ∈ choices) :
    0 ≤ a*2^20 ∧ a*2^20 ≤ rad := by
  have hh := mem_row.mp ha
  norm_num [rad] at hh ⊢;omega

private theorem scarce (A : Finset ℤ) (hA : A.card ≤ 2001) :
    (A ×ˢ row 43 ×ˢ row (4*Q)).card < choices.card := by
  rw [card_product,card_product]
  norm_num [choices,row,Int.card_Ico,Q]
  omega

variable {p : Ranking} {m : ℤ}

theorem Purse.offset (w : Purse p m) (A : Finset ℤ) (hA : A.card ≤ 2001)
    (hp : ∀ c ∈ A, 0 ≤ c) :
    ∃ z, 0 ≤ z ∧ z ≤ rad ∧ ∀ c ∈ A, ∀ i, 0 ≤ i → c+z-24 ≤ i → i ≤ c+z+24 →
      Regular (stamp p) m i := by
  classical
  by_contra! h
  have bad (a : ℤ) (ha : a ∈ choices) :
      ∃ s ∈ A ×ˢ row 43 ×ˢ row (4*Q), Spike p m s.1 (a*2^20) s.2.1 s.2.2 := by
    obtain ⟨c,hc,i,hi,hl,hu,hn⟩ := h _ (valid ha).1 (valid ha).2
    obtain ⟨j,r,hg⟩ := w.spike hl hu hn hi
    exact ⟨(c,j,r),mem_product.mpr ⟨hc,mem_product.mpr ⟨hg.exp,hg.residue⟩⟩,hg⟩
  choose! f hf g using bad
  apply not_le.mpr (scarce A hA)
  apply card_le_card_of_injOn f (fun a ha => hf a ha)
  have no {a b : ℤ} (ha : a ∈ choices) (hb : b ∈ choices) (h : f a = f b)
      (hl : a < b) : False := by
    have hu := g b hb
    rw [← h] at hu
    exact w.spaced (hp _ (mem_product.mp (hf _ ha)).1) (valid ha).1 (valid hb).2
      (by norm_num;omega) (g a ha) hu
  intro a ha b hb he
  exact le_antisymm (not_lt.mp (no hb ha he.symm)) (not_lt.mp (no ha hb he))

theorem Purse.sweep (w : Purse p m) : Sweep (stamp p) m where
  clear := by
    intro a ha
    obtain ⟨z,hz,hb,h⟩ := w.offset {a} (by simp) (by simpa)
    exact ⟨a+z,by omega,by omega,h a (mem_singleton_self _) _ (by omega) (by omega) (by omega)⟩
  sample := by
    intro J hJ
    let A := (Icc (-1000:ℤ) 1000).image (fun a => 2048*J+a*J)
    have hA : A.card ≤ 2001 := card_image_le.trans (by norm_num [Int.card_Icc])
    have low (a : ℤ) (ha : -1000 ≤ a) : 24 ≤ 2048*J+a*J := by
      have := mul_le_mul_of_nonneg_right ha (show 0 ≤ J by omega)
      omega
    obtain ⟨z,hz,hb,h⟩ := w.offset A hA (by
      intro c hc
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
      exact le_trans (by decide) (low _ (mem_Icc.mp ha).1))
    refine ⟨z,hz,hb,?_⟩
    intro a i ha ha' hl hu
    have := low a ha
    exact @h _ (mem_image_of_mem _ (mem_Icc.mpr ⟨ha,ha'⟩)) i (by omega) (by omega) (by omega)

end Erdos195.Swell
