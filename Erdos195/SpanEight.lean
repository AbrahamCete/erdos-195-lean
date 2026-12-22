import Erdos195.SpanDual

/-! # Eight pairs preclude a rapid transfer

Each implication excludes one of the two rescues for the next pair
on one and the same spatial axis. The first path disallows the left
rescue at (177,115); the second disallows the right rescue there.
-/

namespace Erdos195.Span.Rapid

theorem impossible (w : Rapid) : False := by
  have pair {u v : ℤ} (h : 110 ≤ u ∧ u ≤ 179 ∧ 110 ≤ v ∧ v ≤ 179) :
      w.Escape u v ∨ w.dual.Escape v u :=
    w.choice ⟨h.1,h.2.1⟩ h.2.2
  rcases pair (u := 177) (v := 115) (by decide) with h₀|h₀
  · have h₁ : w.dual.Escape 119 175 :=
      (pair (by decide)).resolve_left (fun x => clash h₀ x (by decide) (by unfold Split; decide))
    have h₂ : w.Escape 131 141 :=
      (pair (by decide)).resolve_right (fun x => clash h₁ x (by decide) (by unfold Split; decide))
    have h₃ : w.dual.Escape 177 113 :=
      (pair (by decide)).resolve_left (fun x => clash h₂ x (by decide) (by unfold Split; decide))
    have h₄ : w.Escape 117 175 :=
      (pair (by decide)).resolve_right (fun x => clash h₃ x (by decide) (by unfold Split; decide))
    have h₅ : w.dual.Escape 139 135 :=
      (pair (by decide)).resolve_left (fun x => clash h₄ x (by decide) (by unfold Split; decide))
    have h₆ : w.Escape 175 119 :=
      (pair (by decide)).resolve_right (fun x => clash h₅ x (by decide) (by unfold Split; decide))
    exact clash h₆ h₀ (by decide) (by unfold Split; decide)
  · have h₁ : w.Escape 133 137 :=
      (pair (by decide)).resolve_right (fun x => clash h₀ x (by decide) (by unfold Split; decide))
    have h₂ : w.dual.Escape 177 113 :=
      (pair (by decide)).resolve_left (fun x => clash h₁ x (by decide) (by unfold Split; decide))
    have h₃ : w.Escape 117 175 :=
      (pair (by decide)).resolve_right (fun x => clash h₂ x (by decide) (by unfold Split; decide))
    have h₄ : w.dual.Escape 135 137 :=
      (pair (by decide)).resolve_left (fun x => clash h₃ x (by decide) (by unfold Split; decide))
    exact clash h₄ h₀ (by decide) (by unfold Split; decide)

end Erdos195.Span.Rapid
