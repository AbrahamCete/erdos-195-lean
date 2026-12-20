import Erdos195.LedgePeak

/-!
# Five minimal forbidden rectangles

The rectangle with 28 left and 14 right sites reproduces in one
reflected child. Each of the other four reaches a previously excluded
rectangle. No argument about chronological order is involved.
-/

namespace Erdos195.Switch.Ledge

variable {p : Ranking} {N M : ℕ} {a b : ℤ}

def Wing (a b : ℤ) : Prop :=
  a ≤ 9 ∨ (a ≤ 10 ∧ b ≤ 110) ∨ (a ≤ 13 ∧ b ≤ 55) ∨
    (a ≤ 17 ∧ b ≤ 27) ∨ (a ≤ 19 ∧ b ≤ 21)

def Region (a b : ℤ) : Prop := Wing a b ∨ Wing b a

namespace Bare

theorem loop (w : Bare p N) (hp : Box p N M) (z : Zone p N 28 14) : False := by
  induction M using Nat.strong_induction_on generalizing p with
  | h M ih =>
    obtain ⟨f,h⟩ := w.1.use z (by decide) (by decide)
    have hf := h.bit
    have ht : 1-f = 0 ∨ 1-f = 1 := by omega
    have H := (w.1.down ht).seven (z.down ht) (by omega) (by omega)
    have Z := h.project z (by decide) (by decide) H (v := 28) (by omega)
    have hM := hp (-28) (z _ (by decide) (by decide))
    exact ih _ (by omega : M/2+1+1 < M) (w.down hf).mirror (hp.down hf).mirror
      (Z.mirror.trim le_rfl (by omega))

theorem second (w : Bare p N) (hp : Box p N M) (z : Zone p N 56 11) : False := by
  obtain ⟨f,h⟩ := w.1.use z (by decide) (by decide)
  have hf := h.bit
  have H := w.1.boost z h (by decide) (by decide) (v := 14)
    (.inr ⟨.inr le_rfl,le_rfl⟩)
  exact (w.down hf).loop (hp.down hf) (H.trim (by omega) le_rfl)

theorem third (w : Bare p N) (hp : Box p N M) (z : Zone p N 111 10) : False := by
  obtain ⟨f,h⟩ := w.1.use z (by decide) (by decide)
  rcases h.bit with he|he
  · have H := w.1.boost z h (by decide) (by decide) (v := 14)
      (.inr ⟨.inl he,le_rfl⟩)
    exact (w.down h.bit).loop (hp.down h.bit) (H.trim (by omega) le_rfl)
  · have H := w.1.boost z h (by decide) le_rfl (v := 12) (.inl le_rfl)
    exact (w.down h.bit).second (hp.down h.bit) (H.trim (by omega) (by decide))

theorem fourth (w : Bare p N) (hp : Box p N M) (z : Zone p N 22 18) : False := by
  obtain ⟨f,h⟩ := w.1.use z (by decide) (by decide)
  have hf := h.bit
  have ht : 1-f = 0 ∨ 1-f = 1 := by omega
  have H := (w.1.down ht).nine (z.down ht) (by omega) (by omega)
  have Z := h.project z (by decide) (by decide) H (v := 56) (by omega)
  exact (w.down hf).mirror.second (hp.down hf).mirror (Z.mirror.trim le_rfl (by omega))

theorem square (w : Bare p N) (hp : Box p N M) (z : Zone p N 20 20) : False := by
  obtain ⟨f,h⟩ := w.1.use z (by decide) (by decide)
  have hf := h.bit
  have ht : 1-f = 0 ∨ 1-f = 1 := by omega
  have H := (w.1.down ht).square (z.down ht) (by omega) (by omega)
  have Z := h.project z (by decide) (by decide) H (v := 111) (by omega)
  exact (w.down hf).mirror.third (hp.down hf).mirror (Z.mirror.trim le_rfl (by omega))

theorem wing (w : Bare p N) (hp : Box p N M) (z : Zone p N a b) (h : b ≤ a) : Wing b a := by
  have h₁ (x : 28 ≤ a) (y : 14 ≤ b) := w.loop hp (z.trim x y)
  have h₂ (x : 56 ≤ a) (y : 11 ≤ b) := w.second hp (z.trim x y)
  have h₃ (x : 111 ≤ a) (y : 10 ≤ b) := w.third hp (z.trim x y)
  have h₄ (x : 22 ≤ a) (y : 18 ≤ b) := w.fourth hp (z.trim x y)
  have h₅ (x : 20 ≤ b) := w.square hp (z.trim (x.trans h) x)
  have n₁ : ¬ (28 ≤ a ∧ 14 ≤ b) := fun t => h₁ t.1 t.2
  have n₂ : ¬ (56 ≤ a ∧ 11 ≤ b) := fun t => h₂ t.1 t.2
  have n₃ : ¬ (111 ≤ a ∧ 10 ≤ b) := fun t => h₃ t.1 t.2
  have n₄ : ¬ (22 ≤ a ∧ 18 ≤ b) := fun t => h₄ t.1 t.2
  have n₅ : ¬20 ≤ b := h₅
  unfold Wing
  omega

theorem upper (w : Bare p N) (hp : Box p N M) (z : Zone p N a b) : Region a b := by
  rcases le_total b a with h|h
  · exact .inr (w.wing hp z h)
  · exact .inl (w.mirror.wing hp.mirror z.mirror h)

end Bare

end Erdos195.Switch.Ledge
