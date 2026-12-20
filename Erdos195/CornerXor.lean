import Erdos195.CornerThrough

/-!
# An exclusive-or obstruction at the two lowest bits

A four crossing from one wing to the other creates a constraint on
the two children of the common root phase. Simultaneously fast or
simultaneously slow endpoints of its first pair are both impossible.
-/

namespace Erdos195.Corner

open Direction

/-- Two negative terms, then two terms in the final wing. The first
and third are fast at mesh one. -/
structure Cell (R : RelationZ) (t s a b : ℤ) : Prop where
  left : -t-s ≤ a
  outer : a ≤ -t
  inner : -9 ≤ b
  right : b < 0
  next : t ≤ 2*b-a
  last : 3*b-2*a < 2*t+s
  odd : a%2 ≠ b%2
  fast : Hot R t (2*t+s-1) a 1

variable {R : RelationZ} {t s a b u v i j : ℤ}

namespace Watch

theorem clash (w : Watch R t s) (h : Cell R t s a b) {k : ℤ} (hk : k = 0 ∨ k = 2)
    (fa : Hot R t (2*t+s-1) (a+k) 2) (fb : Hot R t (2*t+s-1) (b+k) 2) : False := by
  obtain ⟨hl,ha,hb,hr,hc,hd,hp,hf⟩ := h
  have hh := buffer_large
  have ht := w.big
  have e : Across 1 (2*b-a) (3*b-2*a) := by unfold Across; omega
  have g : Hot R t (2*t+s-1) (2*b-a) 1 := hf.move (by omega)
  apply w.stage.free a b (2*b-a) (3*b-2*a) hl (by omega) (by omega) hd rfl (by omega) _
    (w.stage.next _ _ (by omega) hr hc (by omega))
  · rcases hk with rfl|rfl
    · exact w.deck.far (by decide : (0:ℤ) < 1) (by decide : (0:ℤ) < 2)
        (by decide) (by decide) hc (by omega) (by omega) e g (fb.move (by omega))
    · exact w.deck.far_left (by decide : (0:ℤ) < 1) (by decide : (0:ℤ) < 2)
        (by decide) (by decide) hc (by omega) (by omega) e g (fa.move (by omega))
  · rcases hk with rfl|rfl
    · exact w.at_left hl ha hb hr hp hf (fa.move (by omega))
    · exact w.at_right hl ha hb hr hp hf (fb.move (by omega))

private theorem mismatch (h : (a-u)%4 = 2 ∧ b%4 = v%4 ∨ a%4 = u%4 ∧ (b-v)%4 = 2)
    (hi : i = a ∨ i = a+2) (hj : j = b ∨ j = b+2) :
    (i%4 = a%4 ∧ j%4 = b%4) ∨ (i%4 = (a+2)%4 ∧ j%4 = (b+2)%4) ∨
    (i%4 = u%4 ∧ j%4 = v%4) ∨ (i%4 = (u+2)%4 ∧ j%4 = (v+2)%4) := by
  omega

theorem conflict (w : Watch R t s) (p : Cell R t s a b) (p' : Cell R t s u v)
    (e : (a-u)%4 = 2 ∧ b%4 = v%4 ∨ a%4 = u%4 ∧ (b-v)%4 = 2) : False := by
  have hot (x : ℤ) : ∃ z, (z = x ∨ z = x+2) ∧ Hot R t (2*t+s-1) z 2 := by
    rcases w.deck.pick x (by decide : (0:ℤ) < 2) (by decide) with h|h
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,h⟩
  obtain ⟨i,hi,fi⟩ := hot a
  obtain ⟨j,hj,fj⟩ := hot b
  rcases mismatch e hi hj with h|h|h|h
  · exact w.clash p (.inl rfl) (fi.move (by omega)) (fj.move (by omega))
  · exact w.clash p (.inr rfl) (fi.move (by omega)) (fj.move (by omega))
  · exact w.clash p' (.inl rfl) (fi.move (by omega)) (fj.move (by omega))
  · exact w.clash p' (.inr rfl) (fi.move (by omega)) (fj.move (by omega))

end Watch
end Erdos195.Corner
