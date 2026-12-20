import Erdos195.CornerXor

/-!
# Sharp additive upper threshold for an alternating corner

Seven extra positions on each side for odd t; nine for even t.
No three-term hypothesis is imposed on either of the first two blocks.
-/

namespace Erdos195.Corner

open Direction

/-- The first forbidden common excess. -/
def excess (t : ℤ) := 9-2*(t%2)

variable {R : RelationZ} {t s l r x k j : ℤ}

private theorem cell (w : Watch R t s) (h : Hot R t (2*t+s-1) j 1)
    (hx : 1 ≤ x) (hk : 0 ≤ k) (hl : 2*x+k ≤ s) (hu : x+2*k < s)
    (hp : x%2 ≠ j%2) (he : (t+k)%2 = j%2) : Cell R t s (-t-2*x-k) (-x) := by
  have hs := w.upper
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,h.move (by omega)⟩

private theorem cells (w : Watch R t s) (hs : s = excess t) (hj : 0 ≤ j) (hj' : j < 2)
    (h : Hot R t (2*t+s-1) j 1) : False := by
  let x := 1+j
  let k := (j-t)%2
  have xh : 1 ≤ x ∧ x ≤ 2 ∧ x%2 ≠ j%2 := by unfold x; omega
  have kh : 0 ≤ k ∧ k ≤ 1 ∧ (t+k)%2 = j%2 := by unfold k; omega
  unfold excess at hs
  have p := cell w h xh.1 kh.1 (by omega) (by omega) xh.2.2 kh.2.2
  by_cases hu : x+2*(k+2) < s
  · have p' := cell w h xh.1 (by omega : 0 ≤ k+2) (by omega) hu xh.2.2 (by omega)
    exact w.conflict p p' (.inl ⟨by omega,rfl⟩)
  · have p' := cell w h (by omega : 1 ≤ x+2) kh.1 (by omega) (by omega) (by omega) kh.2.2
    exact w.conflict p p' (.inr ⟨by omega,by omega⟩)

theorem Watch.impossible (w : Watch R t s) (hs : s = excess t) : False := by
  rcases w.deck.pick 0 (by decide : (0:ℤ) < 1) (by decide) with h|h
  · exact cells w hs (by decide : (0:ℤ) ≤ 0) (by decide) h
  · exact cells w hs (by decide : (0:ℤ) ≤ 1) (by decide) h

theorem Stage.crop (h : Stage R t l r) {l' r' : ℤ} (hl : l' ≤ l) (hr : r' ≤ r) :
    Stage R t l' r' := by
  refine ⟨h.toLine,?_,?_,?_⟩
  · exact fun a b ha ha' hb hb' => h.first a b ha ha' (by omega) hb'
  · exact fun a b ha ha' hb hb' => h.next a b (by omega) ha' hb (by omega)
  · exact fun a b c d ha ha' hd hd' => h.free a b c d (by omega) (by omega) (by omega) (by omega)

/-- Absolute additive excess, independent of the order and of t. -/
theorem Stage.sharp_upper (h : Stage R t l r) (ht : 1000*buffer ≤ t)
    (hl : excess t ≤ l) (hr : excess t ≤ r) : ∃ a d, Inward R t (excess t) a d := by
  by_contra hn
  have w := (h.crop hl hr).watch ht (by unfold excess; omega) (by unfold excess; omega) hn
  exact w.impossible rfl

end Erdos195.Corner
