import Erdos195.AtollBare

/-! # A common residue for the two end strips -/

namespace Erdos195.Atoll
open Rill

variable {N : ℕ} {p : Ranking} {x y : ℤ}

private theorem choose (S T : Finset ℤ) (hs : S.card ≤ 5) (ht : T.card ≤ 5) (m : ℤ) :
    ∃ j : ℤ, (m-j)%16 ∉ S ∧ j%16 ∉ T := by
  let L := S.image (fun i => (m-i)%16) ∪ T
  have hh : L.card ≤ 10 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans hs) ht)
  let A := Finset.Ico (0:ℤ) 16
  have ha : A.card=16 := by simp [A]
  obtain ⟨j,hj,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show L.card < A.card by omega)
  have := Finset.mem_Ico.mp hj
  refine ⟨j,fun h => hb (Finset.mem_union.mpr (.inl
    (Finset.mem_image.mpr ⟨_,h,by omega⟩))),fun h => ?_⟩
  apply hb
  exact Finset.mem_union.mpr (.inr (by rwa [show j%16=j by omega] at h))

/-- The selected residue is common to two strips separated by an
arbitrary gap. At most ten of the sixteen available residues are lost. -/
theorem carpet (h : Well p x coin (span N)) (hg : x+4*strip N < y)
    (hp : x%2 ≠ y%2) (hr : p x < p (x+1)) (hw : p (y-2) < p y) :
    ∃ r : ℤ, (∀ b, x < b → b ≤ x+4*strip N → 64 ∣ b-r → p x < p b) ∧
      (∀ b, y-4*strip N ≤ b → b < y → 64 ∣ b-r → p b < p y) := by
  let l := x+1+(y-x-3)%4
  let m := (y-2-l)/4
  have he : l=y-2-4*m := by unfold m l;omega
  have hl : x < l ∧ l ≤ x+4 := by unfold l;omega
  obtain ⟨S,hs,hs'⟩ := front h hr hl.1 hl.2 (by omega)
  obtain ⟨T,ht,ht'⟩ := back h hg hw
  obtain ⟨j,hj,hj'⟩ := choose S T hs ht m
  refine ⟨y-2-4*j,?_,?_⟩
  · rintro b hb hb' ⟨k,hk⟩
    let i := m-j+16*k
    have hh : l+4*i=b := by unfold i;omega
    by_contra hn
    have ha := hs' i ⟨by omega,by omega,by rwa [hh]⟩
    apply hj
    simpa only [i,show (2:ℤ)^4=16 by decide,Int.add_mul_emod_self_left] using ha
  rintro b hb hb' ⟨k,hk⟩
  let i := j-16*k
  have hh : y-2-4*i=b := by unfold i;omega
  by_contra hn
  have ha := ht' i ⟨by omega,by omega,by rwa [hh]⟩
  apply hj'
  rwa [show i%(2:ℤ)^4=j%16 by unfold i;norm_num] at ha

end Erdos195.Atoll
