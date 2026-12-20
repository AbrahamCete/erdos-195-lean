import Erdos195.Ledge

/-!
# Five increasing costs for a one-sided cap

In particular the bound 31 for width nine in the tile construction
cannot be reduced when the other side has width at least eight.
These statements use no activation on the opposite ray.
-/

namespace Erdos195.Switch.Ledge

variable {p : Ranking} {N : ℕ} {a b f u v : ℤ}

namespace Screen

theorem small (w : Screen p N) (z : Zone p N a b) (ha : 1 ≤ a)
    (hb : 5 ≤ b) (hu : u ≤ 7 ∨ 6 ≤ b ∧ u ≤ 8) : Peak p N u := by
  obtain ⟨f,h⟩ := w.use z ha hb
  have hf := h.bit
  have hh := h.push z (by omega) (by omega) le_rfl
  exact (hh.peak (by omega) (by omega) le_rfl).lift (by omega)

theorem seven (w : Screen p N) (z : Zone p N a b) (ha : 2 ≤ a)
    (hb : 7 ≤ b) : Peak p N 15 := by
  obtain ⟨f,h⟩ := w.use z (by omega) (by omega)
  have hf := h.bit
  have hh := h.push z (by omega) (by omega) (v := 6) (by omega)
  exact ((w.down hf).small hh (by omega) (by omega) (u := 8) (.inr ⟨le_rfl, le_rfl⟩)).lift
    (by omega)

theorem eight (w : Screen p N) (z : Zone p N a b) (ha : 4 ≤ a)
    (hb : 8 ≤ b) : Peak p N 16 := by
  obtain ⟨f,h⟩ := w.use z (by omega) (by omega)
  have hf := h.bit
  have hh := h.push z (by omega) (by omega) le_rfl
  rcases hf with he|he
  · exact ((w.down h.bit).seven hh (by omega) (by omega)).lift (by omega)
  · exact ((w.down h.bit).small hh (by omega) (by omega) (u := 8)
      (.inr ⟨by omega,le_rfl⟩)).lift (by omega)

theorem nine (w : Screen p N) (z : Zone p N a b) (ha : 8 ≤ a)
    (hb : 9 ≤ b) : Peak p N 31 := by
  obtain ⟨f,h⟩ := w.use z (by omega) (by omega)
  have hf := h.bit
  have hh := h.push z (by omega) (by omega) le_rfl
  exact ((w.down hf).eight hh (by omega) (by omega)).lift (by omega)

theorem boost (w : Screen p N) (z : Zone p N a b) (h : Sweep p N f)
    (ha : 2 ≤ a) (hb : 10 ≤ b)
    (hv : v ≤ 12 ∨ (f = 0 ∨ 11 ≤ b) ∧ v ≤ 14) :
    Zone (child p f) N ((a+f)/2) v := by
  have hf := h.bit
  have ht : 1-f = 0 ∨ 1-f = 1 := by omega
  have hp := (w.down ht).small (z.down ht) (by omega) (by omega)
    (u := if 6 ≤ (b+f)/2 then 8 else 7) (by split <;> omega)
  exact h.project z (by omega) (by omega) hp (by split <;> omega)

/-- Three lifts from the first two-sided 10 by 10 square. -/
theorem square (w : Screen p N) (z : Zone p N a b) (ha : 10 ≤ a)
    (hb : 10 ≤ b) : Peak p N 89 := by
  obtain ⟨f,h⟩ := w.use z (by omega) (by omega)
  have hf := h.bit
  have z₁ := w.boost z h (by omega) hb (v := 12) (.inl le_rfl)
  have w₁ := w.down hf
  obtain ⟨g,t⟩ := w₁.use z₁ (by omega) (by omega)
  have hg := t.bit
  have z₂ := w₁.boost z₁ t (by omega) (by omega) (v := 14)
    (.inr ⟨.inr (by decide),le_rfl⟩)
  obtain ⟨k,s⟩ := (w₁.down hg).use z₂ (by omega) (by omega)
  have hk := s.bit
  have z₃ := s.push z₂ (by omega) (by omega) (v := 12) (by omega)
  have p₁ := (z₃.peak (by omega) (by omega) le_rfl).lift (v := 23) (by omega)
  have p₂ := p₁.lift (v := 45) (by omega)
  exact p₂.lift (by omega)

end Screen

end Erdos195.Switch.Ledge
