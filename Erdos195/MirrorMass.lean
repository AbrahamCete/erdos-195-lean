import Erdos195.MirrorLinear

/-!
# Consequences for permutations of all integers

The first two visits of every triple counted up to a horizon N lie
before N, but there is no upper bound on the time of its third visit.
-/

open Finset

namespace Erdos195.Mirror

/-- The window indices with few earlier arms, expressed in the
original direction of the permutation. -/
noncomputable def exceptional (f : ℕ ≃ ℤ) (O N C : ℕ) :=
  (Ico O (O+N)).filter fun i => C*#(starts f.symm.injective (f i)) ≤ N

theorem visits (D : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (f : ℕ ≃ ℤ), ¬ HasMonotoneAP f 4 →
      ∀ (O N : ℕ), C ≤ N → D*#(exceptional f O N C) ≤ N := by
  obtain ⟨C,hC,h⟩ := linear D
  refine ⟨C,hC,?_⟩
  intro f h4 O N hn
  let J := exceptional f O N C
  have ht : Runs.During f.symm O N (J.image f) := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    rw [f.symm_apply_apply]
    exact mem_Ico.mp (mem_filter.mp hi).1
  have hl (b : ℤ) (hb : b ∈ J.image f) :
      C*#(starts f.symm.injective b) ≤ N := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp hi).2
  have hh := h f.symm.injective ((fourFree_iff f).mpr h4) hn ht hl
  rwa [card_image_of_injective _ f.injective] at hh

/-- A concrete quadratic bound on the number of ordered triples with
their centre in a given window, counted by the first two points. -/
theorem mass (f : ℕ ≃ ℤ) (h4 : ¬ HasMonotoneAP f 4)
    (O N : ℕ) (hn : 9^24 ≤ N) :
    N^2 ≤ 2*9^24*(∑ i ∈ Ico O (O+N), #(starts f.symm.injective (f i))) := by
  let I := Ico O (O+N)
  let J := exceptional f O N (9^24)
  let g (i : ℕ) := #(starts f.symm.injective (f i))
  have sub : J ⊆ I := filter_subset _ _
  have ht : Runs.During f.symm O N (J.image f) := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    rw [f.symm_apply_apply]
    exact mem_Ico.mp (sub hi)
  have hl (b : ℤ) (hb : b ∈ J.image f) :
      9^24*#(starts f.symm.injective b) ≤ N := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp hi).2
  have hh := scale (D := 2) (by decide +kernel) f.symm.injective
    ((fourFree_iff f).mpr h4) hn ht hl
  rw [card_image_of_injective _ f.injective] at hh
  have hi : #I = N := by simp [I]
  have hc : N ≤ 2*#(I \ J) := by rw [card_sdiff_of_subset sub,hi];omega
  have hv : #(I \ J)*N ≤ 9^24*(∑ i ∈ I, g i) := by
    calc
      _ = ∑ _ ∈ I \ J, N := by simp
      _ ≤ ∑ i ∈ I \ J, 9^24*g i := by
        apply sum_le_sum
        intro i hw
        obtain ⟨hi,hj⟩ := mem_sdiff.mp hw
        exact (lt_of_not_ge (fun h => hj (mem_filter.mpr ⟨hi,h⟩))).le
      _ ≤ ∑ i ∈ I, 9^24*g i :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
      _ = _ := (mul_sum _ _ _).symm
  change N^2 ≤ 2*9^24*(∑ i ∈ I, g i)
  nlinarith only [Nat.mul_le_mul_right N hc,hv]

end Erdos195.Mirror
