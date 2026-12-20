import Erdos195.LocalSandwich

/-!
# Transport in locally directional windows

The windows can be much shorter than the interval to be crossed.
In one window, two points after the same threshold give a whole later
parity class to their right. Iterating this observation costs only one
binary digit per window, with no phase coherence assumption.
-/

namespace Erdos195.Direction

structure Corridor (R : RelationZ) (O H : ℤ) : Prop extends Line R where
  pos : 0 < H
  patch : ∀ a : ℤ, O ≤ a → Window R (a-56000*H) (a+56000*H)

namespace Corridor

variable {R : RelationZ} {O H a q x y t : ℤ}

/-- At any origin and mesh in the corridor the parity sandwich holds
on a segment of physical radius 4H, before rounding to the lattice. -/
theorem plate (w : Corridor R O H) (ha : O ≤ a) (hq : 0 < q) (hb : q ≤ H) :
    ∃ (j : ℤ) (A : ℤ → Prop), 0 ≤ j ∧ j < 2 ∧
      (∀ i l, i ≤ l → A l → A i) ∧
      ∀ i l, -4*H ≤ q*i → q*i ≤ 4*H → -4*H ≤ q*l → q*l ≤ 4*H →
        i%2 = j → l%2 ≠ j → (R (a+q*i) (a+q*l) ↔ A i) := by
  let M := 4*H/q
  have hm : 0 < M := (Int.le_ediv_iff_mul_le hq).mpr (by omega : 1*q ≤ 4*H)
  have he : q*M ≤ 4*H := by rw [mul_comm]; exact Int.ediv_mul_le _ hq.ne'
  have hw := (w.patch a ha).affine a hq (A := -14000*M) (B := 14000*M)
    (by rw [show q*(-14000*M) = -14000*(q*M) by ring]; omega)
    (by rw [show q*(14000*M) = 14000*(q*M) by ring]; omega)
  obtain ⟨j,A,h₁,h₂,hn,hr⟩ := local_sandwich hw hm le_rfl le_rfl
  have fits (i : ℤ) (hl : -4*H ≤ q*i) (hu : q*i ≤ 4*H) : -M ≤ i ∧ i ≤ M := by
    have := (Int.le_ediv_iff_mul_le hq).mpr (show -i*q ≤ 4*H by rw [neg_mul,mul_comm]; omega)
    exact ⟨by unfold M; omega,(Int.le_ediv_iff_mul_le hq).mpr (by rwa [mul_comm])⟩
  refine ⟨j,A,h₁,h₂,hn,fun i l hi hi' hl hl' => ?_⟩
  exact hr _ _ (fits i hi hi').1 (fits i hi hi').2 (fits l hl hl').1 (fits l hl hl').2

/-- A rising edge extends to every odd multiple to its right. -/
theorem right (w : Corridor R O H) (ha : O ≤ a) (hq : 0 < q) (hb : q ≤ H)
    (hr : R a (a+q)) {i : ℤ} (hi : 0 < i) (ho : i%2 = 1) (hu : q*i ≤ 4*H) :
    R a (a+q*i) := by
  obtain ⟨j,A,h₁,h₂,hn,h⟩ := w.plate ha hq hb
  have he := mul_pos hq hi
  by_cases hj : j = 0
  · have hs := h 0 1 (by simp; omega) (by simp; omega) (by simp; omega)
      (by simp; omega) (by omega) (by omega)
    have ht := h 0 i (by simp; omega) (by simp; omega) (by omega) hu (by omega) (by omega)
    simp only [mul_zero,mul_one,add_zero] at hs ht
    exact ht.mpr (hs.mp hr)
  · apply (w.total (by omega : a ≠ a+q*i)).resolve_right
    intro hy
    have hs := h 1 0 (by simp; omega) (by simp; omega) (by simp; omega)
      (by simp; omega) (by omega) (by omega)
    have ht := h i 0 (by omega) hu (by simp; omega) (by simp; omega) (by omega) (by omega)
    simp only [mul_zero,mul_one,add_zero] at hs ht
    exact w.asymm hr (hs.mpr (hn _ _ hi (ht.mp hy)))

/-- The dual extension at the right endpoint. -/
theorem left (w : Corridor R O H) (ha : O ≤ a) (hq : 0 < q) (hb : q ≤ H)
    (hr : R (a-q) a) {i : ℤ} (hi : 0 < i) (ho : i%2 = 1) (hu : q*i ≤ 4*H) :
    R (a-q*i) a := by
  obtain ⟨j,A,h₁,h₂,hn,h⟩ := w.plate ha hq hb
  have he := mul_pos hq hi
  by_cases hj : j = 0
  · apply (w.total (by omega : a-q*i ≠ a)).resolve_right
    intro hy
    have hs := h 0 (-1) (by simp; omega) (by simp; omega) (by simp; omega)
      (by simp; omega) (by omega) (by omega)
    have ht := h 0 (-i) (by simp; omega) (by simp; omega) (by rw [mul_neg]; omega)
      (by rw [mul_neg]; omega) (by omega) (by omega)
    simp only [mul_neg,mul_zero,mul_one,add_zero,← sub_eq_add_neg] at hs ht
    exact w.asymm hr (hs.mpr (ht.mp hy))
  · have hs := h (-1) 0 (by simp; omega) (by simp; omega) (by simp; omega)
      (by simp; omega) (by omega) (by omega)
    have ht := h (-i) 0 (by rw [mul_neg]; omega) (by rw [mul_neg]; omega)
      (by simp; omega) (by simp; omega) (by omega) (by omega)
    simp only [mul_neg,mul_zero,mul_one,add_zero,← sub_eq_add_neg] at hs ht
    exact ht.mpr (hn _ _ (by omega) (hs.mp hr))

/-- If two consecutive lattice points both follow t, so does a
complete rightward half-lattice in this patch. -/
theorem strand (w : Corridor R O H) (ha : O ≤ a) (hq : 0 < q) (hb : q ≤ H)
    (h₀ : R t a) (h₁ : R t (a+q)) :
    ∃ j : ℤ, 0 ≤ j ∧ j < 2 ∧ ∀ i : ℤ, 0 < i → q*i ≤ 4*H → i%2 = j → R t (a+q*i) := by
  obtain ⟨j,A,hj,hj',hn,h⟩ := w.plate ha hq hb
  have hh : q*j ≤ q := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp [hq.le]
  have hg (b : ℤ) (hl : 0 ≤ b) (hu : b < 2) : R t (a+q*b) := by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;> simpa
  have hl := mul_nonneg hq.le hj
  by_cases he : A j
  · refine ⟨1-j,by omega,by omega,fun i hi hu hf => ?_⟩
    have := mul_pos hq hi
    exact w.trans (hg _ hj hj') ((h j i (by omega) (by omega) (by omega)
      hu (by omega) (by omega)).mpr he)
  · refine ⟨j,hj,hj',fun i hi hu hf => ?_⟩
    have := mul_pos hq hi
    have hq' : 0 ≤ q*(1-j) ∧ q*(1-j) ≤ q := by rw [mul_sub,mul_one]; omega
    apply w.trans (hg (1-j) (by omega) (by omega))
    apply (w.total (show a+q*(1-j) ≠ a+q*i from fun eq => by
      have := mul_left_cancel₀ hq.ne' (add_left_cancel eq)
      omega)).resolve_right
    intro hr
    exact he (hn _ _ (by omega) ((h i (1-j) (by omega) hu (by omega)
      (by omega) hf (by omega)).mp hr))

end Corridor
end Erdos195.Direction
