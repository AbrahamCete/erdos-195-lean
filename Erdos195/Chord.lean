import Erdos195.RayOrder

/-!
# Sharp one-sided padding for odd chords

A triple-free order on the *finite* interval [x, x + 2d] already
decides the comparison across an odd chord of length d based on
the first unit comparison. No extrapolation to a full ray is needed.
-/

namespace Erdos195

structure Segment (R : RelationZ) (L H : ℤ) : Prop extends Line R where
  turn : ∀ x d : ℤ, L ≤ x → 0 < d → x+2*d ≤ H →
    (R x (x+d) ↔ ¬ R (x+d) (x+2*d))

namespace Segment

variable {R : RelationZ} {L H x d : ℤ}

theorem shift (h : Segment R L H) (hx : L ≤ x) (hd : 0 < d) (hu : x+3*d ≤ H) :
    R x (x+d) ↔ R (x+2*d) (x+2*d+d) := by
  have ht := h.turn (x+d) d (by omega) hd (by omega)
  rw [show x+d+d = x+2*d by ring, show x+d+2*d = x+2*d+d by ring] at ht
  rw [h.turn x d hx hd (by omega),ht,not_not]

theorem even_shift (h : Segment R L H) (hx : L ≤ x) (hd : 0 < d) (k : ℕ)
    (hu : x+2*(k:ℤ)*d+d ≤ H) :
    R x (x+d) ↔ R (x+2*(k:ℤ)*d) (x+2*(k:ℤ)*d+d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x+2*((k+1:ℕ):ℤ)*d = x+2*(k:ℤ)*d+2*d by push_cast; ring] at hu ⊢
    exact (ih (by omega)).trans (h.shift (hx.trans (le_add_of_nonneg_right (by positivity)))
      hd (by omega))

theorem reflect (h : Segment R L H) : Segment (fun i j => R (-j) (-i)) (-H) (-L) := by
  refine ⟨h.toLine.rev.pull (s := fun i => -i) (fun _ _ h => neg_injective h),?_⟩
  intro i j hi hj hu
  have ht := h.turn (-(i+2*j)) j (by omega) hj (by omega)
  rw [show -(i+2*j)+j = -(i+j) by ring,show -(i+2*j)+2*j = -i by ring] at ht
  rw [ht,not_not]

/-- At the two ends of the interval the induction is used in opposite
spatial directions. The two length-two edges are an even number of
steps apart and cannot point in opposite directions. -/
theorem odd_chord (h : Segment R L H) (hx : L ≤ x) (k : ℕ)
    (hu : x+2*(2*(k:ℤ)+1) ≤ H) :
    R x (x+(2*(k:ℤ)+1)) ↔ R x (x+1) := by
  induction k generalizing R L H x with
  | zero => simp
  | succ k ih =>
    let d : ℤ := 2*(k:ℤ)+3
    rw [show 2*((k+1:ℕ):ℤ)+1 = d by unfold d; omega] at hu ⊢
    have hd : 3 ≤ d := by unfold d; omega
    have h₁ : R (x+2) (x+d) ↔ R x (x+1) := by
      have hh := ih h (x := x+2) (by omega) (by unfold d at *; omega)
      have hs := h.shift hx (d := 1) (by decide) (by omega)
      rw [show x+2+(2*(k:ℤ)+1) = x+d by unfold d; ring] at hh
      simpa using hh.trans (by simpa using hs.symm : R (x+2) (x+2+1) ↔ R x (x+1))
    have h₂ : R (x+d) (x+2*d-2) ↔ ¬ R x (x+1) := by
      have hh := ih h.reflect (x := -(x+2*d-2)) (by omega) (by unfold d at *; omega)
      change R (-(-(x+2*d-2)+(2*(k:ℤ)+1))) (-(-(x+2*d-2))) ↔
        R (-(-(x+2*d-2)+1)) (-(-(x+2*d-2))) at hh
      rw [neg_neg,show -(-(x+2*d-2)+(2*(k:ℤ)+1)) = x+d by unfold d; ring,
          show -(-(x+2*d-2)+1) = x+2*d-3 by ring] at hh
      have he := h.even_shift (x := x+1) (d := 1) (by omega) (by decide) (2*k+1)
        (by unfold d at *; omega)
      rw [show x+1+2*((2*k+1:ℕ):ℤ)*1 = x+2*d-3 by unfold d; omega,
          show x+2*d-3+1 = x+2*d-2 by ring] at he
      have ht := h.turn _ 1 hx (by decide) (by omega)
      rw [show x+2*1 = x+1+1 by ring] at ht
      rw [hh,← he,ht,not_not]
    have h₃ := h.even_shift hx (d := 2) (by decide) (k+1) (by unfold d at *; omega)
    rw [show x+2*((k+1:ℕ):ℤ)*2 = x+2*d-2 by unfold d; omega,sub_add_cancel] at h₃
    have h₄ := h.turn _ d hx (by omega) hu
    constructor
    · intro he
      by_contra hn
      have ha := h.trans he ((h.flip (by omega : x+2 ≠ x+d)).mpr (mt h₁.mp hn))
      exact h₄.mp he (h.trans (h₂.mpr hn) (h₃.mp ha))
    · intro he
      by_contra hn
      have hb := not_not.mp (mt h₄.mpr hn)
      have hc := (h.flip (by omega : x+d ≠ x+2*d-2)).mpr (fun hl => h₂.mp hl he)
      exact hn (h.trans (h₃.mpr (h.trans hc hb)) (h₁.mpr he))

theorem odd (h : Segment R L H) {y : ℤ} (hx : L ≤ x) (hxy : x < y)
    (hp : x%2 ≠ y%2) (hu : 2*y-x ≤ H) : R x y ↔ R x (x+1) := by
  let k := ((y-x)/2).toNat
  have he : x+(2*(k:ℤ)+1) = y := by unfold k; omega
  simpa only [he] using h.odd_chord hx k (by omega)

theorem parity (h : Segment R L H) :
    ∃ f : ℤ, 0 ≤ f ∧ f < 2 ∧ ∀ x : ℤ, L ≤ x → x+1 ≤ H → (R x (x+1) ↔ x%2 = f) := by
  have class₀ (x : ℤ) (hx : L ≤ x) (hu : x+1 ≤ H) (hp : x%2 = L%2) :
      R x (x+1) ↔ R L (L+1) := by
    have hs := h.even_shift (x := L) le_rfl (d := 1) (by decide) ((x-L)/2).toNat (by omega)
    rw [show L+2*(((x-L)/2).toNat:ℤ)*1 = x by omega] at hs
    exact hs.symm
  have class₁ (x : ℤ) (hx : L ≤ x) (hu : x+1 ≤ H) (hp : x%2 ≠ L%2) :
      R x (x+1) ↔ ¬ R L (L+1) := by
    have hs := h.even_shift (x := L+1) (by omega) (d := 1) (by decide)
      ((x-L-1)/2).toNat (by omega)
    rw [show L+1+2*(((x-L-1)/2).toNat:ℤ)*1 = x by omega] at hs
    have ht := h.turn L 1 le_rfl (by decide) (by omega)
    rw [show L+2*1 = L+1+1 by omega,hs] at ht
    rw [ht,not_not]
  by_cases hm : R L (L+1)
  · refine ⟨L%2,by omega,by omega,?_⟩
    intro x hx hu
    by_cases hp : x%2 = L%2
    · exact iff_of_true ((class₀ x hx hu hp).mpr hm) hp
    · exact iff_of_false (fun h => (class₁ x hx hu hp).mp h hm) hp
  · refine ⟨1-L%2,by omega,by omega,?_⟩
    intro x hx hu
    by_cases hp : x%2 = L%2
    · exact iff_of_false (mt (class₀ x hx hu hp).mp hm) (by omega)
    · exact iff_of_true ((class₁ x hx hu hp).mpr hm) (by omega)

end Segment
end Erdos195
