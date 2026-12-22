import Erdos195.BillowBill

/-!
# Large disjoint packs at many distinct steps

The sublattice is selected before the erasures. The exact common step
can be selected afterwards; it is a bounded multiple of the selected
sublattice. This also bounds the multiplicity across sublattices.
-/

namespace Erdos195.Billow

open Finset

variable {X z L P B H h : ℕ} {w : ℕ → ℕ} {E : Finset ℕ}

def Dense (w : ℕ → ℕ) (X z L P B d : ℕ) (E : Finset ℕ) :=
  ∃ U, Pack w X z L d E U ∧ X < 2^56 * P^4 * B^3 * U.card

theorem Rich.dense (r : Rich w X z L P B h) (hm : 0 < 64*P*B)
    (he : 2^32 * P^3 * B^2 * E.card ≤ X) :
    ∃ q ∈ Icc 1 (262144*(64*P*B)), Dense w X z L P B (q*h) E := by
  obtain ⟨S,hs,g⟩ := r E he
  have ne : (steps (64*P*B) h).Nonempty :=
    ⟨_,mem_image_of_mem (fun q => q*h) (mem_Icc.mpr
      (show 1 ≤ 1 ∧ 1 ≤ 262144*(64*P*B) by omega))⟩
  obtain ⟨d,hd,U,hu,t⟩ := hs.extract ne
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
  refine ⟨q,hq,U,hu,?_⟩
  have c := t.trans (Nat.mul_le_mul_right _ steps_bound)
  apply lt_of_lt_of_eq (g.trans_le (Nat.mul_le_mul_left _ c))
  ring

/-- All displacements have a surviving sublattice. -/
def Service (w : ℕ → ℕ) (X z L P B H : ℕ) :=
  ∀ u : ℕ, 0 < u → u ≤ H → ∃ h, (h = u ∨ h = H+u) ∧ Rich w X z L P B h

/-- Many steps, each with a large, vertex-disjoint pack of its own.
Different packs are not required to be disjoint from one another. -/
def Fleet (w : ℕ → ℕ) (X z L P B H : ℕ) (E : Finset ℕ) :=
  ∃ D : Finset ℕ, X ≤ 2^31 * P^3 * B^2 * D.card ∧
    ∀ d ∈ D, H < 2*d ∧ d ≤ 524288*L ∧ Dense w X z L P B d E

theorem Service.fleet (s : Service w X z L P B H) (hm : 0 < 64*P*B)
    (e : 64*P*B*H = L) (eq : P*L = X) (he : 2^32 * P^3 * B^2 * E.card ≤ X) :
    Fleet w X z L P B H E := by
  let A := Ioc (H/2) H
  let Q := Icc 1 (262144*(64*P*B))
  have select : ∀ u ∈ A, ∃ h q : ℕ, (h = u ∨ h = H+u) ∧ q ∈ Q ∧
      Dense w X z L P B (q*h) E := by
    intro u hu
    obtain ⟨l,r⟩ := mem_Ioc.mp hu
    obtain ⟨h,hh,rich⟩ := s u (by omega) r
    obtain ⟨q,hq,pack⟩ := rich.dense hm he
    exact ⟨h,q,hh,hq,pack⟩
  choose! j q good using select
  let f := fun u => q u * j u
  let D := A.image f
  have bound : A.card ≤ (D ×ˢ Q).card := by
    refine card_le_card_of_injOn (fun u => (f u,q u)) ?_ ?_
    · intro u hu
      exact mem_product.mpr ⟨mem_image_of_mem _ hu,(good u hu).2.1⟩
    · intro u hu v hv g
      obtain ⟨d,c⟩ := Prod.mk.inj g
      have l := (mem_Icc.mp (good u hu).2.1).1
      unfold f at d
      rw [← c] at d
      have := Nat.mul_left_cancel l d
      have := (good u hu).1
      have := (good v hv).1
      have := mem_Ioc.mp hu
      have := mem_Ioc.mp hv
      omega
  refine ⟨D,?_,?_⟩
  · have c : H ≤ 2*(D.card*(262144*(64*P*B))) := by
      unfold A Q at bound
      rw [card_product,Nat.card_Ioc,Nat.card_Icc,Nat.add_sub_cancel] at bound
      omega
    rw [← eq,← e]
    apply le_trans (Nat.mul_le_mul_left P (Nat.mul_le_mul_left _ c))
    exact le_of_eq (by ring)
  · intro d hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    obtain ⟨g,b,c⟩ := good u hu
    obtain ⟨l,r⟩ := mem_Icc.mp b
    have := mem_Ioc.mp hu
    refine ⟨?_,?_,c⟩
    · have a := Nat.mul_le_mul_right (j u) l
      unfold f
      omega
    · apply le_trans (Nat.mul_le_mul r (show j u ≤ 2*H by omega))
      rw [← e]
      exact le_of_eq (by ring)

end Erdos195.Billow
