import Erdos195.PrismFrame

/-! # Realization of a system of local coordinates -/

namespace Erdos195.Prism.Ladder
open Mantissa

variable {L : Ladder} {F : Frame → Prop}

theorem clean (P : L.Atlas F) {f : ℕ ≃ ℤ} (hf : L.Follows (row P) f) :
    Excludes F f.symm := by
  intro w hs hw
  obtain ⟨hab,h₁⟩ := hf hw.1
  obtain ⟨hbc,h₂⟩ := hf hw.2.1
  obtain ⟨hcd,h₃⟩ := hf hw.2.2
  let i := L.slot w.b
  have ha := (L.slot_le w.a i).mp hab
  have hb := L.here w.b
  have hin := w.next (L.gap i) ha hb
  obtain ⟨hfirst,hlast⟩ := alternate P w hs i hin
  have hu : L.slot w.d ≤ i+1 := (L.slot_le _ _).mpr hin.2.2.2
  change i ≤ L.slot w.c at hbc
  by_cases hd : L.slot w.d = i
  · have hc : L.slot w.c = i := by omega
    have h₂' := h₂ hc.symm
    have h₃' := h₃ (hc.trans hd.symm)
    rw [hc] at h₂'
    rw [hd] at h₃'
    exact (row P i).asymm h₂' (hfirst.mp (hlast.mpr h₃'))
  have h : (row P i).lt w.a w.b := by
    rcases lt_or_eq_of_le hab with h | h
    · exact enter P w hs i h hin (by omega)
    exact h₁ h
  by_cases hc : L.slot w.c = i
  · have h₂' := h₂ hc.symm
    rw [hc] at h₂'
    exact (row P i).asymm h₂' (hfirst.mp h)
  have hu' : L.slot w.d = i+1 := by omega
  have h₃' := h₃ (by omega)
  rw [hu'] at h₃'
  exact (row P i).asymm (hlast.mp h) (reversed P w hs i ha hb h₃')

/-- All visits, not just those in the sample, satisfy the exact cuts. -/
theorem model (P : L.Atlas F) :
    ∃ f : ℕ ≃ ℤ, Cuts L.R f ∧ Excludes F f.symm := by
  obtain ⟨f,hf⟩ := L.realize (row P)
  exact ⟨f, L.cuts _ hf, clean P hf⟩

end Erdos195.Prism.Ladder
