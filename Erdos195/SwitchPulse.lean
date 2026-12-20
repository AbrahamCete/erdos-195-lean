import Erdos195.Switch

/-!
# A single slow point doubles the fast coverage

All heights in this module are in ray coordinates. Reversing the axis
sends the results to the opposite ray; its bit may be different.
-/

namespace Erdos195.Switch

variable {p : Ranking} {N : ℕ} {a b f y t : ℤ}

namespace Lane

/-- If payment uses the fourth point, the third is already present
by the near-point clause applied to that fourth point. -/
theorem reflect (h : Lane p N f) {x y}
    (hx : x%2 = f) (hy : y%2 ≠ f) (hz : 0 ≤ y) (hlt : x < y)
    (ht : p x < p y) (hp : p y < N) : p (2*y-x) < N := by
  rcases h.pay x y hx hy hz hlt ht hp with hc | hd
  · exact hc
  exact (h.near _ _ (by omega) (by omega) (by omega) (by omega) hd).trans hd

theorem slow (h : Lane p N f) : 1-f = 0 ∨ 1-f = 1 := by
  have := h.bit
  omega

/-- Fast points below the slow point are old. Their reflections
supply the second half of a full interval, not just its endpoint. -/
theorem double (h : Lane p N f) (hy : child p (1-f) (y-1) < N) :
    Zone (child p f) N 0 (2*y-2*f) := by
  have hb := h.bit
  intro i hi hu
  unfold child at hy ⊢
  let z := 2*(y-1)+(1-f)
  have hz : z%2 ≠ f := by unfold z; omega
  by_cases he : 2*i+f < z
  · exact (h.near _ z (by omega) hz (by omega) he hy).trans hy
  let r := 2*z-(2*i+f)
  have hr : r%2 = f := by unfold r; omega
  have h₀ : 0 ≤ r := by unfold r z; omega
  have hl : r < z := by unfold r; omega
  have H := h.reflect hr hz (by omega) hl (h.near r z hr hz h₀ hl hy) hy
  rwa [show 2*z-r = 2*i+f by unfold r; omega] at H

/-- A negative-first node also pays for cross-sign pairs ending at
the closest nonnegative slow point. -/
theorem charge (h : Lane p N f) (hs : Apart p N)
    (hp : p (1-f) < N) (hn : Zone (child p f) N t 0) :
    Zone (child p f) N t t := by
  have hb := h.bit
  intro i hi hu
  by_cases hi' : i < 0
  · exact hn i hi hi'
  by_cases hi'' : i < 2-2*f
  · have H : child p (1-f) (1-1) < N := by simpa [child] using hp
    exact h.double H i (by omega) (by omega)
  let v := 1-2*f-i
  have hv := hn v (by unfold v; omega) (by unfold v; omega)
  unfold child at hv ⊢
  have ha : 2*v+f < 0 := by unfold v; omega
  have hc := h.reflect (x := 2*v+f) (y := 1-f) (by omega) (by omega)
    (by omega) (by omega) (hs _ _ ha (by omega) hv hp) hp
  rwa [show 2*(1-f)-(2*v+f) = 2*i+f by unfold v; omega] at hc

end Lane

/-- The nonnegative support reaches at least the indicated length. -/
def Peak (p : Ranking) (N : ℕ) (u : ℤ) := ∃ x, u ≤ x+1 ∧ p x < N

theorem Peak.lift {u v} (h : Peak (child p f) N u) (hv : v ≤ 2*u-1+f) :
    Peak p N v := by
  obtain ⟨x,hx,hp⟩ := h
  exact ⟨2*x+f, by omega, hp⟩

theorem Zone.peak {u} (h : Zone p N a b) (ha : 0 ≤ a) (hb : 1 ≤ b) (hu : u ≤ b) :
    Peak p N u := ⟨b-1, by omega, h _ (by omega) (by omega)⟩

theorem Lane.amplify {u v} (h : Lane p N f)
    (hp : Peak (child p (1-f)) N u) (hv : v ≤ 2*u-2*f) :
    Zone (child p f) N 0 v := by
  obtain ⟨x,hx,hp⟩ := hp
  have hh : child p (1-f) (x+1-1) < N := by simpa using hp
  exact (h.double hh).trim le_rfl (by omega)

namespace Loose

/-- With five consecutive nonnegative points we reach seven; with
six we reach eight. Only the single negative anchor -1 is needed. -/
theorem small (w : Loose p N) (z : Zone p N a b) (ha : 1 ≤ a)
    (hb : 5 ≤ b) {u : ℤ} (hu : u ≤ 7 ∨ 6 ≤ b ∧ u ≤ 8) :
    Peak p N u := by
  obtain ⟨f,h⟩ := w.1.root.run (.inr (z.trim ha hb))
  have hf := h.bit
  have H := z.down h.slow
  have hy := H ((b+f)/2-1) (by omega) (by omega)
  have D := h.double hy
  exact (D.peak le_rfl (by omega) le_rfl).lift (by omega)

/-- Two consecutive activations: seven on the right and two on the
left force a right point of coordinate at least fourteen. -/
theorem middle (w : Loose p N) (z : Zone p N 2 7) : Peak p N 15 := by
  obtain ⟨f,h⟩ := w.1.root.run (.inr (z.trim (by decide) (by decide)))
  have hf := h.bit
  have H := z.down h.slow
  have hy := H ((7+f)/2-1) (by omega) (by omega)
  have H' := (z.down hf).join (h.double hy) (by omega) le_rfl
  have p8 : Peak (child p f) N 8 :=
    (w.down hf).small H' (by omega) (by omega) (.inr ⟨by omega, le_rfl⟩)
  exact p8.lift (by omega)

/-- This amplification does not presume sign separation. -/
theorem boost (w : Loose p N) (z : Zone p N a b) (h : Lane p N f)
    (ha : 4 ≤ a) (hb : 10 ≤ b) {v : ℤ}
    (hv : v ≤ 12 ∨ (f = 0 ∨ 11 ≤ b) ∧ v ≤ 14) :
    Zone (child p f) N ((a+f)/2) v := by
  have hf := h.bit
  have H := z.down h.slow
  have hp := (w.down h.slow).small H (by omega) (by omega)
    (u := if 6 ≤ (b+f)/2 then 8 else 7) (by split <;> omega)
  exact (z.down hf).join (h.amplify hp (by split <;> omega)) (by omega) le_rfl

end Loose

end Erdos195.Switch
