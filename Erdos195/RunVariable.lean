import Erdos195.RunRatio

/-!
# A moving-step bound for run compression

A fresh nonzero common difference may be chosen at every marked cut.
Nestedness and the two-coordinate estimate keep the number of substantial
differences under control.
-/

open Finset

namespace Erdos195.Runs

def Simple (p : Ranking) (S : Finset ℤ) (K : ℕ) (w : ℤ) : Prop :=
  ∃ d : ℤ, 0 < d ∧ #(rim (past p S w) d) ≤ K

variable {p : Ranking} {S M : Finset ℤ} {K L j N : ℕ}

theorem simple_of_rim {w d : ℤ} (hd : d ≠ 0) (h : #(rim (past p S w) d) ≤ K) :
    Simple p S K w := by
  rcases hd.lt_or_gt with h0 | h0
  · exact ⟨-d,by omega,by rw [rim_neg]; exact h⟩
  · exact ⟨d,h0,h⟩

def options (e : ℤ) (L : ℕ) : Finset ℤ :=
  (Icc 1 (L:ℤ) ×ˢ Icc 1 (L:ℤ)).image (fun z => e*z.2/z.1)

theorem num_options (e : ℤ) (L : ℕ) : #(options e L) ≤ L*L := by
  refine card_image_le.trans ?_
  simp only [card_product,Int.card_Icc]
  rw [show ((L:ℤ)+1-1).toNat = L by omega]

theorem option {d e : ℤ} (h : Aligned d e L) : d ∈ options e L := by
  obtain ⟨i,j,hi,hj,he⟩ := h
  refine mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_Icc.mpr hi,mem_Icc.mpr hj⟩,?_⟩
  change e*j/i = d
  rw [← he,Int.mul_ediv_cancel _ (by omega : i ≠ 0)]

/-- There is no restriction on the location or cardinality of outliers,
nor on the choice of step at other thresholds. -/
theorem variable_bound (hp : Function.Injective p) (h4 : FourFree p)
    (sub : M ⊆ S) (hm : ∀ w ∈ M, Simple p S K w)
    (cap : #S ≤ N) (hn : N ≤ 3^j) (hL : 0 < L) :
    #M ≤ K*K*(2*N/L+1) + L*L*(K*toll j (2*K+1)) := by
  classical
  rcases M.eq_empty_or_nonempty with h0 | he
  · simp [h0]
  obtain ⟨v,hv,hM,hU,_⟩ := last_cut M S p sub he
  obtain ⟨e,he',hu⟩ := hm v hv
  let B := K*K*(2*N/L+1)
  let A := M.filter (fun w => #(past p S w) ≤ B)
  have ha : #A ≤ B := by
    rcases A.eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    obtain ⟨w,hw,hi,_,_⟩ :=
      last_cut A S p ((filter_subset _ M).trans sub) h0
    exact (card_le_card hi).trans (mem_filter.mp hw).2
  let F (d : ℤ) := M.filter (fun w => 0 < d ∧ #(rim (past p S w) d) ≤ K)
  have cl (w : ℤ) (hw : w ∈ M \ A) : ∃ d ∈ options e L, w ∈ F d := by
    obtain ⟨hw1,hw2⟩ := mem_sdiff.mp hw
    obtain ⟨d,hd,hs⟩ := hm _ hw1
    have sub' : past p S w ⊆ past p S v := by
      intro x hx
      obtain ⟨h1,h2⟩ := mem_past.mp hx
      exact mem_past.mpr ⟨h1,h2.trans (mem_past.mp (hM hw1)).2⟩
    rcases aligned_or_small hd he' hL sub' ((card_le_card hU).trans cap) hs hu
      with h | h
    · exact ⟨d,option h,mem_filter.mpr ⟨hw1,hd,hs⟩⟩
    · exact absurd (mem_filter.mpr ⟨hw1,h⟩) hw2
  have bf (d : ℤ) (_ : d ∈ options e L) : 1*#(F d) ≤ K*toll j (2*K+1) := by
    rw [one_mul]
    rcases (F d).eq_empty_or_nonempty with h0 | ⟨w,hw⟩
    · simp [h0]
    have hd := (mem_filter.mp hw).2.1
    exact fixed hp h4 hd.ne' ((filter_subset _ M).trans sub)
      (fun _ hw => (mem_filter.mp hw).2.2) (cap.trans hn)
  have h := (union_price F cl bf).trans
    (Nat.mul_le_mul_right _ (num_options e L))
  rw [one_mul,card_sdiff_of_subset (show A ⊆ M by exact filter_subset _ _)] at h
  unfold B at ha
  omega

end Erdos195.Runs
