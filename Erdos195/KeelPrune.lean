import Erdos195.KeelPair

/-! # Site and step blacklists on a narrow band of large meshes -/

namespace Erdos195.Keel

open Finset

def band (N D : ℕ) := Ico (N*D) ((N+1)*D)

def clearSteps (W : Finset ℕ) (N D : ℕ) :=
  (band N D).filter fun d => ∀ h ∈ Icc 1 N, h*d ∉ W

def clearSites (E F : Finset ℕ) (D d : ℕ) :=
  range D \ (E.image (·%d) ∪ F.image (fun i => d-1-i%d))

def Clear (E F W : Finset ℕ) (x y : ℕ) :=
  let t := x+y+1
  x ∉ E ∧ x+t ∉ E ∧ x+2*t ∉ E ∧ y ∉ F ∧ t ∉ W

variable {N K D h j d e x y z : ℕ} {E F W : Finset ℕ}

theorem band.step (hd : d ∈ band N D) (he : e ∈ band N D)
    (hh : h ∈ Icc 1 N) (hj : h < j) : h*d < j*e := by
  obtain ⟨_,hh⟩ := mem_Icc.mp hh
  obtain ⟨hl,hu⟩ := mem_Ico.mp hd
  obtain ⟨l,u⟩ := mem_Ico.mp he
  rw [add_mul,one_mul] at hu u
  calc
    _ < h*(N*D+D) := Nat.mul_lt_mul_of_pos_left hu (by omega)
    _ ≤ (h+1)*(N*D) := by
      rw [mul_add,add_mul (h:ℕ),one_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hh) _
    _ ≤ _ := Nat.mul_le_mul hj l

theorem band.unique (hd : d ∈ band N D) (he : e ∈ band N D)
    (hh : h ∈ Icc 1 N) (hj : j ∈ Icc 1 N) (eq : h*d = j*e) : d=e := by
  have h₁ := (mem_Icc.mp hh).1
  rcases lt_trichotomy h j with u|u|u
  · exact False.elim ((band.step hd he hh u).ne eq)
  · subst j;exact Nat.eq_of_mul_eq_mul_left h₁ eq
  exact False.elim ((band.step he hd hj u).ne eq.symm)

theorem clearSteps.size (W : Finset ℕ) (N D : ℕ) : D ≤ #(clearSteps W N D)+#W := by
  let S := band N D \ clearSteps W N D
  have find (d) (hd : d ∈ S) : ∃ h ∈ Icc 1 N, h*d ∈ W := by
    obtain ⟨l,r⟩ := mem_sdiff.mp hd
    by_contra! h
    exact r (mem_filter.mpr ⟨l,h⟩)
  choose! g hg hv using find
  have b : S.card ≤ W.card := by
    refine card_le_card_of_injOn (fun d => g d*d) (fun d hd => hv d hd) ?_
    intro d hd e he eq
    exact band.unique (mem_sdiff.mp hd).1 (mem_sdiff.mp he).1 (hg _ hd) (hg _ he) eq
  have h : #(band N D) ≤ S.card+#(clearSteps W N D) := card_le_card_sdiff_add_card
  rw [band,Nat.card_Ico,add_mul,one_mul] at h
  omega

theorem clearSites.size (E F : Finset ℕ) (D d : ℕ) :
    D ≤ #(clearSites E F D d)+(#E+#F) := by
  unfold clearSites
  have r := card_le_card_sdiff_add_card (s := range D)
    (t := E.image (·%d) ∪ F.image (fun i => d-1-i%d))
  rw [card_range] at r
  exact r.trans (Nat.add_le_add_left ((card_union_le ..).trans
    (Nat.add_le_add card_image_le card_image_le)) _)

end Erdos195.Keel
