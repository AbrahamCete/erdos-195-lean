import Erdos195.DirectionTier

/-!
# Two short steps suffice in a directional window

If the signs toggle at steps 1 and 2, the usual odd-chord rule still
holds in the interior, despite not assuming clean longer chords.
-/

namespace Erdos195.Direction

structure Calm (R : RelationZ) (L H : ℤ) : Prop extends Tier R L H where
  turn : ∀ x d : ℤ, L ≤ x → 0 < d → d ≤ 2 → x+2*d ≤ H →
    (R x (x+d) ↔ ¬ R (x+d) (x+2*d))

namespace Calm

variable {R : RelationZ} {L H x d : ℤ}

theorem dual (c : Calm R L H) : Calm (fun x y => R (-y) (-x)) (-H) (-L) := by
  refine ⟨c.toTier.dual,?_⟩
  intro i j hi hj hj' hu
  have ht := c.turn (-(i+2*j)) j (by omega) hj hj' (by omega)
  rw [show -(i+2*j)+j = -(i+j) by ring, show -(i+2*j)+2*j = -i by ring] at ht
  rw [ht,not_not]

theorem even_shift (c : Calm R L H) (hx : L ≤ x) (hd : 0 < d) (hd' : d ≤ 2)
    (k : ℕ) (hu : x+2*(k:ℤ)*d+d ≤ H) :
    R x (x+d) ↔ R (x+2*(k:ℤ)*d) (x+2*(k:ℤ)*d+d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x+2*((k+1:ℕ):ℤ)*d = x+2*(k:ℤ)*d+2*d by push_cast; ring] at hu ⊢
    let a := x+2*(k:ℤ)*d
    have ha : L ≤ a := hx.trans (le_add_of_nonneg_right (by positivity))
    have ht := c.turn (a+d) d (by omega) hd hd' (by unfold a; omega)
    rw [show a+d+d = a+2*d by ring, show a+d+2*d = a+2*d+d by ring] at ht
    rw [ih (by omega)]
    change R a (a+d) ↔ R (a+2*d) (a+2*d+d)
    rw [c.turn a d ha hd hd' (by omega),ht,not_not]

theorem parity (c : Calm R L H) :
    ∃ f : ℤ, 0 ≤ f ∧ f < 2 ∧ ∀ x : ℤ, L ≤ x → x+1 ≤ H → (R x (x+1) ↔ x%2 = f) := by
  classical
  let f := if R L (L+1) then L%2 else 1-L%2
  refine ⟨f,by unfold f; split <;> omega,by unfold f; split <;> omega,?_⟩
  intro x hx hu
  by_cases hp : x%2 = L%2
  · have hs := c.even_shift (x := L) le_rfl (d := 1) (by decide) (by decide)
      ((x-L)/2).toNat (by omega)
    rw [show L+2*(((x-L)/2).toNat:ℤ)*1 = x by omega] at hs
    rw [← hs]
    unfold f
    split
    · exact iff_of_true (by assumption) hp
    · exact iff_of_false (by assumption) (by omega)
  · have hs := c.even_shift (x := L+1) (d := 1) (by omega) (by decide) (by decide)
      ((x-L-1)/2).toNat (by omega)
    rw [show L+1+2*(((x-L-1)/2).toNat:ℤ)*1 = x by omega] at hs
    have ht := c.turn L 1 le_rfl (by decide) (by decide) (by omega)
    rw [show L+2*1 = L+1+1 by omega,hs] at ht
    rw [← not_iff_not,← ht]
    unfold f
    split
    · exact iff_of_true (by assumption) hp
    · exact iff_of_false (by assumption) (by omega)

private def Aligned (R : RelationZ) (L H d : ℤ) :=
  ∀ x : ℤ, L ≤ x → x+d ≤ H → R x (x+1) → R x (x+d)

private theorem right (c : Calm R L H) (k : ℕ) (hd : d = 2*(k:ℤ)+3)
    (ih : Aligned R L H (d-2)) (hx : L ≤ x) (hu : x+3*d ≤ H)
    (he : R x (x+1)) : R x (x+d) := by
  obtain ⟨j,h₀,h₁,hp⟩ := c.parity
  have hj := (hp x hx (by omega)).mp he
  have ha := ih (x+2) (by omega) (by omega)
    ((hp _ (by omega) (by omega)).mpr (by omega))
  have hb := ih (x+2*d-2) (by omega) (by omega)
    ((hp _ (by omega) (by omega)).mpr (by omega))
  rw [show x+2+(d-2) = x+d by omega] at ha
  have hc : R (x+2*d-2) (x+d) := by
    apply (c.total (by omega : x+d ≠ x+2*d-2)).resolve_left
    intro ht
    apply c.rising (x+2) (d-2) (by omega) (by omega) (by omega) (by omega)
    rw [show x+2+(d-2) = x+d by omega]
    exact ha
    · rw [show x+2+(d-2) = x+d by omega,show x+2+2*(d-2) = x+2*d-2 by omega]
      exact ht
    · rw [show x+2+2*(d-2) = x+2*d-2 by omega, show x+2+3*(d-2) = x+2*d-2+(d-2) by omega]
      exact hb
  by_contra hn
  have hl := c.trans ha ((c.total (by omega : x ≠ x+d)).resolve_left hn)
  have hr := c.trans hc ((c.either hx (by omega : 0 < d) (by omega) (by omega)).resolve_left hn)
  have ht := c.even_shift hx (d := 2) (by decide) (by decide) (k+1) (by omega)
  rw [show x+2*((k+1:ℕ):ℤ)*2 = x+2*d-2 by omega, sub_add_cancel] at ht
  exact c.asymm hl (ht.mpr hr)

private theorem aligned (c : Calm R L H) (k : ℕ)
    (hu : L+5*(2*(k:ℤ)+1) ≤ H) : Aligned R L H (2*(k:ℤ)+1) := by
  induction k generalizing R L H with
  | zero => simp [Aligned]
  | succ k ih =>
    let d := 2*(k:ℤ)+3
    rw [show 2*((k+1:ℕ):ℤ)+1 = d by unfold d; omega] at hu ⊢
    intro x hx hh he
    by_cases hr : x+3*d ≤ H
    · exact c.right k rfl (by rw [show d-2 = 2*(k:ℤ)+1 by unfold d; omega]
                              exact ih c (by unfold d at *; omega)) hx hr he
    have ht := c.even_shift hx (d := 1) (by decide) (by decide) (k+1) (by unfold d at *; omega)
    rw [show x+2*((k+1:ℕ):ℤ)*1 = x+d-1 by unfold d; omega, sub_add_cancel] at ht
    have hc : Aligned (fun x y => R (-y) (-x)) (-H) (-L) (d-2) := by
      rw [show d-2 = 2*(k:ℤ)+1 by unfold d; omega]
      exact ih c.dual (by unfold d at *; omega)
    have hh' := c.dual.right (x := -(x+d)) k (d := d) rfl hc (by omega) (by omega)
    change R (-(-(x+d)+1)) (-(-(x+d))) → R (-(-(x+d)+d)) (-(-(x+d))) at hh'
    rw [neg_neg,show -(-(x+d)+1) = x+d-1 by omega,show -(-(x+d)+d) = x by omega] at hh'
    exact hh' (ht.mp he)

theorem chord (c : Calm R L H) (hd : 0 < d) (ho : d%2 = 1)
    (hw : L+5*d ≤ H) (hl : L+d ≤ x) (hu : x+2*d ≤ H) :
    R x (x+d) ↔ R x (x+1) := by
  have h := c.aligned (d/2).toNat (by omega)
  rw [show 2*((d/2).toNat:ℤ)+1 = d by omega] at h
  refine ⟨fun he => ?_,h x (by omega) (by omega)⟩
  by_contra hn
  obtain ⟨j,h₀,h₁,hp⟩ := c.parity
  have hj := mt (hp x (by omega) (by omega)).mpr hn
  have h₁' := h (x-d) (by omega) (by omega) ((hp _ (by omega) (by omega)).mpr (by omega))
  have h₂' := h (x+d) (by omega) (by omega) ((hp _ (by omega) (by omega)).mpr (by omega))
  have ht := c.rising (x-d) d (by omega) hd (by omega) (by omega)
  rw [show x-d+d = x by omega,show x-d+2*d = x+d by omega,show x-d+3*d = x+d+d by omega] at ht
  exact ht (by simpa using h₁') he h₂'

end Calm
end Erdos195.Direction
