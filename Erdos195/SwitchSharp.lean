import Erdos195.SwitchBuild
import Erdos195.SwitchLimit
import Erdos195.SwitchSafety

/-!
# Sharp two-sided coverage with switches at mixed dyadic nodes

Both versions have the same frontier. The upper direction allows
independent preferences on the rays, with most nodes exempt from
sorting. The lower direction gives a closed prefix of a permutation.
No assertion of progress from one such prefix to another is made.
-/

namespace Erdos195.Switch

variable {a b : ℤ}

private def reflect : ℤ ≃ ℤ where
  toFun x := -1-x
  invFun x := -1-x
  left_inv x := by dsimp; omega
  right_inv x := by dsimp; omega

theorem closed_back {p : Ranking} {N : ℕ} (h : Closed p N) : Closed (back p) N := by
  intro x y he ht hu
  unfold back at he ht hu ⊢
  rw [show -1-(2*y-x) = 2*(-1-y)-(-1-x) by omega] at ht hu ⊢
  rw [show -1-(3*y-2*x) = 3*(-1-y)-2*(-1-x) by omega]
  exact h _ _ he ht hu

def Realized (a b : ℤ) := ∃ (e : ℕ ≃ ℤ) (N : ℕ),
  Closed e.symm N ∧ Tight e.symm N ∧ Zone e.symm N a b

def Trial (a b : ℤ) := ∃ (p : Ranking) (N : ℕ),
  Function.Injective p ∧ Loose p N ∧ Zone p N a b

theorem Realized.mirror (h : Realized a b) : Realized b a := by
  obtain ⟨e,N,hc,ht,hz⟩ := h
  exact ⟨e.trans reflect,N,closed_back hc,ht.mirror,hz.mirror⟩

theorem Can.realize (h : Can a b) : Realized a b := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨e,N,hD⟩ := T.draw
  obtain ⟨hc,hh⟩ := certified hD.layouts
  exact ⟨e,N,hc,hh,fun x hl hr => (hD.seen x).mpr (ht x hl hr)⟩

theorem lower (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Fits a b) : Realized a b := by
  rcases assemble h ha hb with H | H
  · exact H.realize
  · exact H.realize.mirror

theorem Realized.trial (h : Realized a b) : Trial a b := by
  obtain ⟨e,N,_,ht,hz⟩ := h
  exact ⟨e.symm,N,e.symm.injective,ht.loose,hz⟩

theorem Trial.fits (h : Trial a b) : Fits a b := by
  obtain ⟨p,N,hi,hw,hz⟩ := h
  exact upper hw hi hz

/-- Sharp classification with exact closure and the full two-old
same-ray test at all mixed nodes. -/
theorem sharp (ha : 0 ≤ a) (hb : 0 ≤ b) : Realized a b ↔ Fits a b :=
  ⟨fun h => h.trial.fits,lower ha hb⟩

/-- Same classification after dropping closure and weakening the
priorities, even allowing the two rays to select bits independently. -/
theorem relaxed (ha : 0 ≤ a) (hb : 0 ≤ b) : Trial a b ↔ Fits a b :=
  ⟨Trial.fits,fun h => (lower ha hb h).trial⟩

theorem symmetric (ha : 0 ≤ a) : Realized a a ↔ a ≤ 10 := by
  rw [sharp ha ha]
  unfold Fits
  omega

theorem strip (ha : 0 ≤ a) : (∀ b : ℤ, 0 ≤ b → Realized a b) ↔ a ≤ 9 := by
  constructor
  · intro h
    have := (h 15 (by decide)).trial.fits
    unfold Fits at this
    omega
  · exact fun h _ hb => lower ha hb (.inl h)

theorem impossible : ¬ Trial 11 11 := by
  intro h
  have := h.fits
  unfold Fits at this
  omega

theorem critical : Realized 10 14 :=
  lower (by decide) (by decide) (.inr (.inr (.inl ⟨rfl,le_rfl⟩)))

end Erdos195.Switch
