import Erdos195.AperturePulse

/-!
# One-ray escape: the local comparisons needed at a fixed mesh

There is no assumption on the negative ray, or on four-term progressions
in the spatially decreasing direction. The two eventual hypotheses used
below will be obtained both from square-root windows and from a fixed
finite list of odd factors.
-/

namespace Erdos195.Escape

open Direction

def R (p : Ranking) : RelationZ := fun a b => p a < p b

def Up (p : Ranking) : Prop :=
  ∀ a t : ℤ, 0 ≤ a → 0 < t → p a < p (a+t) → p (a+t) < p (a+2*t) →
    p (a+2*t) < p (a+3*t) → False

/-- Only probes at even distances at most sixteen from an endpoint are needed. -/
structure Gate (p : Ranking) (x : ℤ) : Prop where
  grid : ∃ H, 1000 ≤ H ∧ Corridor (R p) x H
  arriving : ∀ {y g : ℤ}, x < y → y ≤ 3*x → x%2 ≠ y%2 →
    0 < g → g%2 = 0 → g ≤ 16 → p x < p (x+1) → p (y-g) < p y → p x < p y
  leaving : ∀ {y g : ℤ}, x < y → y ≤ 3*x → x%2 ≠ y%2 →
    0 < g → g%2 = 0 → g ≤ 16 → p x < p (x+g) → p (y-1) < p y → p x < p y

def Doors (p : Ranking) := ∃ T : ℤ, ∀ x : ℤ, T ≤ x → Gate p x

structure Road (p : Ranking) : Prop where
  inj : Function.Injective p
  up : Up p
  nodes : AtNodes Doors p

variable {p : Ranking} {x y z : ℤ}

theorem line (hp : Function.Injective p) : Line (R p) :=
  ⟨fun h => not_lt_of_gt h,fun h k => lt_trans h k,fun h => lt_or_gt_of_ne (hp.ne h)⟩

theorem Up.child (h : Up p) {j : ℤ} (hj : 0 ≤ j) :
    Up (child p j) := by
  intro a t ha ht h₁ h₂ h₃
  have hh := h (2*a+j) (2*t) (by omega) (by omega)
  unfold Erdos195.child at h₁ h₂ h₃
  rw [show 2*a+j+2*t = 2*(a+t)+j by omega,
      show 2*a+j+2*(2*t) = 2*(a+2*t)+j by omega,
      show 2*a+j+3*(2*t) = 2*(a+3*t)+j by omega] at hh
  exact hh h₁ h₂ h₃

theorem Road.child (h : Road p) (j : ℤ) (hj : 0 ≤ j) :
    Road (Erdos195.child p j) := ⟨child_inj h.inj _,h.up.child hj,h.nodes.descend j⟩

theorem Gate.either (h : Gate p x) {a g : ℤ} (ha : x ≤ a) (hg : 0 < g) (hu : g ≤ 16) :
    p a < p (a+g) ∨ p (a+g) < p (a+2*g) := by
  obtain ⟨H,hh,w⟩ := h.grid
  exact (w.patch a ha).either (by omega) hg (by omega)

theorem Gate.low (h : Gate p x) (hxy : x < y) (hu : y ≤ 3*x) (hp : x%2 ≠ y%2)
    (hi : p x < p (x+1)) (hj : p z < p y) (he : z%2 = y%2)
    (hl : y-z ≤ 16) (hr : z-y ≤ 16) : p x < p y := by
  have hn : y ≠ z := by rintro rfl; omega
  by_cases hz : z < y
  · exact h.arriving hxy hu hp (by omega) (by omega) hl hi
      (by rwa [show y-(y-z) = z by omega])
  obtain ⟨H,hh,w⟩ := h.grid
  have ha := (w.patch y hxy.le).either (a := y-(z-y)) (by omega) (by omega : 0 < z-y)
    (by omega)
  rw [show y-(z-y)+(z-y) = y by omega,show y-(z-y)+2*(z-y) = z by omega] at ha
  exact h.arriving hxy hu hp (by omega) (by omega) hr hi (ha.resolve_right (w.asymm hj))

theorem Gate.high (h : Gate p x) (hxy : x < y) (hu : y ≤ 3*x) (hp : x%2 ≠ y%2)
    (hi : p x < p z) (hj : p (y-1) < p y) (he : z%2 = x%2)
    (hl : x-z ≤ 16) (hr : z-x ≤ 16) : p x < p y := by
  have hn : x ≠ z := by rintro rfl; omega
  by_cases hz : x < z
  · exact h.leaving hxy hu hp (by omega) (by omega) hr
      (by rwa [show x+(z-x) = z by omega]) hj
  obtain ⟨H,hh,w⟩ := h.grid
  have ha := (w.patch x le_rfl).either (a := z) (by omega) (by omega : 0 < x-z) (by omega)
  rw [show z+(x-z) = x by omega,show z+2*(x-z) = x+(x-z) by omega] at ha
  exact h.leaving hxy hu hp (by omega) (by omega) hl (ha.resolve_left (w.asymm hi)) hj

/-- Among three indices one simultaneously avoids both strict minima. -/
theorem lanes {α : Type*} [LinearOrder α] (f g : ℤ → α) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ i j k : ℤ, 0 ≤ i ∧ i ≤ 2 ∧ 0 ≤ j ∧ j ≤ 2 ∧ 0 ≤ k ∧ k ≤ 2 ∧
      f j < f i ∧ g k < g i := by
  by_contra! h
  have ban (i j k : ℤ) (hi : 0 ≤ i ∧ i ≤ 2) (hj : 0 ≤ j ∧ j ≤ 2)
      (hk : 0 ≤ k ∧ k ≤ 2) (hjk : j ≠ k) (hu : f i < f j) (hv : f i < f k) : False := by
    have := h j i k hj.1 hj.2 hi.1 hi.2 hk.1 hk.2 hu
    have := h k i j hk.1 hk.2 hi.1 hi.2 hj.1 hj.2 hv
    exact hjk (hg (le_antisymm ‹g j ≤ g k› ‹g k ≤ g j›))
  have h₀ : 0 ≤ (0:ℤ) ∧ (0:ℤ) ≤ 2 := by decide
  have h₁ : 0 ≤ (1:ℤ) ∧ (1:ℤ) ≤ 2 := by decide
  have h₂ : 0 ≤ (2:ℤ) ∧ (2:ℤ) ≤ 2 := by decide
  rcases lt_or_gt_of_ne (hf.ne (by decide : (0:ℤ) ≠ 1)) with h01|h10
  · rcases lt_or_gt_of_ne (hf.ne (by decide : (0:ℤ) ≠ 2)) with h02|h20
    · exact ban _ _ _ h₀ h₁ h₂ (by decide) h01 h02
    · exact ban _ _ _ h₂ h₀ h₁ (by decide) h20 (h20.trans h01)
  · rcases lt_or_gt_of_ne (hf.ne (by decide : (1:ℤ) ≠ 2)) with h12|h21
    · exact ban _ _ _ h₁ h₀ h₂ (by decide) h10 h12
    · exact ban _ _ _ h₂ h₀ h₁ (by decide) (h21.trans h10) h21

end Erdos195.Escape
