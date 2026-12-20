import Erdos195.RunFixed

/-!
# Multiplicity-sensitive growth of positive subset sums

The total cost of n positive increments with at most R copies per value
is at least 1+n²/(2R) distinct sums. This elementary ordered argument
applies to a labelled family and requires no dissociativity.
-/

open Finset

namespace Erdos195.Event

def sums (H : Finset ℤ) (g : ℤ → ℤ) :=
  H.powerset.image fun A => ∑ x ∈ A, g x

variable {H A : Finset ℤ} {g : ℤ → ℤ} {u t : ℤ} {R : ℕ}

theorem mem_sums : u ∈ sums H g ↔ ∃ A ⊆ H, ∑ x ∈ A, g x = u := by
  simp only [sums,mem_image,mem_powerset]

theorem sum_mono (sub : A ⊆ H) : sums A g ⊆ sums H g := by
  intro u hu
  obtain ⟨B,hB,he⟩ := mem_sums.mp hu
  exact mem_sums.mpr ⟨B,hB.trans sub,he⟩

/-- Adding a maximal increment creates at least one new sum for each
distinct value, including the maximum itself. -/
theorem gain (hp : ∀ t ∈ H, 0 < g t) (ht : t ∈ H)
    (htop : ∀ x ∈ H, g x ≤ g t) :
    #(sums (H.erase t) g) + #(H.image g) ≤ #(sums H g) := by
  let V := ∑ x ∈ H, g x
  let f (z : ℤ) := if z = g t then V else V-z
  have above (z : ℤ) (hz : z ∈ H.image g) :
      f z ∈ sums H g \ sums (H.erase t) g := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · by_cases he : g i = g t
      · exact mem_sums.mpr ⟨H,Subset.rfl,by simp [f,V,he]⟩
      · refine mem_sums.mpr ⟨H.erase i,erase_subset _ _,?_⟩
        simp [f,V,he]
        exact eq_sub_of_add_eq (sum_erase_add _ _ hi)
    · intro he
      obtain ⟨B,hB,hf⟩ := mem_sums.mp he
      have hh := sum_le_sum_of_subset_of_nonneg (f := g) hB
        (fun j hj _ => (hp j (mem_of_mem_erase hj)).le)
      rw [hf] at hh
      have hsum : ∑ x ∈ H.erase t, g x + g t = V := sum_erase_add _ _ ht
      have := hp t ht
      have := htop i hi
      unfold f at hh
      split at hh <;> omega
  have inj : Set.InjOn f ↑(H.image g) := by
    intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have := hp i hi
    have := hp j hj
    unfold f at he
    split_ifs at he <;> omega
  have h := card_le_card_of_injOn f above inj
  have := card_sdiff_add_card_eq_card (sum_mono (g := g) (erase_subset t H))
  omega

theorem square (hp : ∀ t ∈ H, 0 < g t)
    (hm : ∀ z ∈ H.image g, #(H.filter fun t => g t = z) ≤ R) :
    #H^2+2*R ≤ 2*R*#(sums H g) := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    rcases H.eq_empty_or_nonempty with h0 | he
    · simp [h0,sums]
    obtain ⟨t,ht,htop⟩ := exists_max_image H g he
    have earlier := ih (H.erase t) (erase_ssubset ht)
      (fun z hz => hp z (mem_of_mem_erase hz)) (fun v hv =>
        (card_le_card (filter_subset_filter _ (erase_subset t H))).trans
          (hm v (image_mono g (erase_subset t H) hv)))
    have num : #H ≤ #(H.image g)*R := by
      let F (z : ℤ) := H.filter fun t => g t = z
      have h := Runs.union_price (I := H.image g) (S := H) F (D := 1)
        (fun t ht => ⟨g t,mem_image_of_mem g ht,mem_filter.mpr ⟨ht,rfl⟩⟩)
        (fun v hv => by rw [one_mul];exact hm _ hv)
      simpa using h
    have cost := Nat.mul_le_mul_left (2*R) (gain hp ht htop)
    have hcard : #H = #(H.erase t)+1 := (card_erase_add_one ht).symm
    rw [hcard] at num ⊢
    nlinarith only [earlier,cost,num]

end Erdos195.Event
