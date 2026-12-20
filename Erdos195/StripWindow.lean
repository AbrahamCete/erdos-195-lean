import Erdos195.StripMass
import Erdos195.PeakTotal

/-!
# Unconditional moving-window mass and simultaneous high degrees

The centre has to be in the given window; the first point may be
earlier, and there is no upper bound on the time of the last point.
-/

open Finset

namespace Erdos195.Strip

open Mirror

noncomputable def block (f : ℕ ≃ ℤ) (O N : ℕ) := (Ico O (O+N)).image f

variable {f : ℕ ≃ ℤ} {b : ℤ} {R : Finset ℤ} {q O N : ℕ}

theorem mem_block : b ∈ block f O N ↔ O ≤ f.symm b ∧ f.symm b < O+N := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [f.symm_apply_apply]
    exact mem_Ico.mp hi
  · intro h
    exact mem_image.mpr ⟨f.symm b,mem_Ico.mpr h,f.apply_symm_apply _⟩

theorem size (f : ℕ ≃ ℤ) (O N : ℕ) : #(block f O N) = N := by
  rw [block,card_image_of_injective _ f.injective,Nat.card_Ico]
  omega

theorem old_size (f : ℕ ≃ ℤ) (O : ℕ) : #(old f.symm.injective O) = O := by
  rw [Peak.prefix_eq,card_image_of_injective _ f.injective,card_range]

theorem history {p : Ranking} (hp : Function.Injective p) (hb : p b < N) :
    loss (earlier p (old hp N) b) b = starts hp b := by
  ext a
  have hh := Peak.mem_history (hp := hp) (x := a) (y := b) (N := N)
  rw [Peak.mem_deficit,mem_old (x := b),and_iff_right hb,and_iff_right hb] at hh
  simp only [mem_loss,mem_earlier,and_assoc]
  exact hh

/-- After 13q previous visits, *any* run of 24q consecutive arrivals
still centres at least q² ordered triples, even after an arbitrary
deletion of q centres. -/
theorem robust_window (f : ℕ ≃ ℤ) (ho : 13*q ≤ O) (hr : #R ≤ q) :
    q^2 ≤ ∑ b ∈ block f O (24*q) \ R, #(starts f.symm.injective b) := by
  let W := old f.symm.injective (O+24*q)
  let X := old f.symm.injective O
  let Y := block f O (24*q)
  have he : Before f.symm X Y :=
    fun _ ha _ hb => (mem_old.mp ha).trans_le (mem_block.mp hb).1
  have hw : W = X ∪ Y := by
    ext x
    simp only [W,X,Y,mem_union,mem_old,mem_block]
    omega
  have hx : 13*q ≤ #X := by unfold X;rwa [old_size]
  refine le_trans (mass f.symm.injective hw he hx (size _ _ _) hr) ?_
  apply sum_le_sum
  intro b hb
  have hh := (mem_block.mp (mem_sdiff.mp hb).1).2
  exact (congrArg Finset.card (history f.symm.injective hh)).le

/-- At least q distinct centres, each with at least q/24 distinct
earlier partners, in a time window with no restrictions on its origin. -/
theorem dense (f : ℕ ≃ ℤ) (O q : ℕ) :
    q ≤ #((block f O (37*q)).filter fun b => q ≤ 24*#(starts f.symm.injective b)) := by
  by_contra! h
  let R := (block f O (37*q)).filter fun b => q ≤ 24*#(starts f.symm.injective b)
  let Y := block f (O+13*q) (24*q)
  have hr : #R < q := h
  have hm : q^2 ≤ ∑ b ∈ Y \ R, #(starts f.symm.injective b) :=
    robust_window f (by omega) hr.le
  have hq : 0 < q := by omega
  have hh : 24*(∑ b ∈ Y \ R, #(starts f.symm.injective b)) ≤ 24*q*(q-1) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ Y \ R, (q-1) := by
        apply sum_le_sum
        intro b hb
        obtain ⟨hb1,hb2⟩ := mem_sdiff.mp hb
        have h1 := mem_block.mp hb1
        have h2 : b ∈ block f O (37*q) := mem_block.mpr (by omega)
        have hn : 24*#(starts f.symm.injective b) < q := lt_of_not_ge
          (fun h => hb2 (mem_filter.mpr ⟨h2,h⟩))
        omega
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (size _ _ _).le)
  have hn := Nat.mul_lt_mul_of_pos_left (show q-1 < q by omega) (by omega : 0 < 24*q)
  nlinarith only [hm,hh,hn]

end Erdos195.Strip
