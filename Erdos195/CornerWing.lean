import Erdos195.DeckFar
import Erdos195.CornerFrame

/-!
# Transmitting the last wing's phases to the first wing

The central block need not have a known internal order: two
four-term progressions use one of its comparisons in opposite ways.
-/

namespace Erdos195.Corner

open Direction

/-- Only the bounded-excess case is needed for the sharp upper bound. -/
structure Watch (R : RelationZ) (t s : ℤ) : Prop where
  stage : Stage R t s s
  deck : Deck R t (2*t+s-1)
  big : 1000*buffer ≤ t
  lower : 7 ≤ s
  upper : s ≤ 9

variable {R : RelationZ} {t s a b q g i j : ℤ}

theorem Stage.watch (h : Stage R t s s) (ht : 1000*buffer ≤ t)
    (hs : 7 ≤ s) (hu : s ≤ 9) (he : ¬∃ a d, Inward R t s a d) : Watch R t s := by
  have hh := buffer_large
  have w : Loaded R t (2*t+s-1) := by
    refine ⟨h.window (by omega) (by omega) he,?_⟩
    intro x d hx hd hy hm hi hj
    have hr : R (x-d) x := h.trans
      (h.first _ (-1) (by omega) hm (by omega) (by omega))
      (h.next _ _ (by omega) (by omega) hx (by omega))
    exact h.free (x-d) x (x+d) (x+2*d) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hr hi hj
  exact ⟨h,w.deck (by omega),ht,hs,hu⟩

namespace Watch

/-- Carry an edge forward, starting on the other side of two terms
in the intervening central block. -/
theorem carry (w : Watch R t s) (ha : -t-s ≤ a) (hb : b < 0) (hab : a < b)
    (hl : 0 ≤ -a+2*b) (hu : -2*a+3*b < t)
    (hc : t ≤ -3*a+4*b) (hd : -4*a+5*b < 2*t+s)
    (he : R (-3*a+4*b) (-4*a+5*b)) : R a b := by
  have h := w.stage
  have hx : R (-2*a+3*b) (-a+2*b) := by
    apply (h.total (by omega : -2*a+3*b ≠ -a+2*b)).resolve_right
    intro hr
    exact h.free _ _ _ _ (by omega) (by omega) (by omega) hd (by omega) (by omega)
      hr (h.trans (h.first _ b (by omega) hu (by omega) hb)
        (h.next _ _ (by omega) hb hc (by omega))) he
  apply (h.total hab.ne).resolve_right
  exact h.free (-2*a+3*b) (-a+2*b) b a (by omega) (by omega) ha (by omega)
    (by omega) (by omega) hx (h.first _ _ hl (by omega) (by omega) hb)

/-- The last edge of the progression is interior and has the same
two residue labels as its first edge. -/
theorem send (w : Watch R t s) (ha : -t-s ≤ a) (hb : b < 0) (hab : a < b)
    (hl : 0 ≤ -a+2*b) (hu : -2*a+3*b < t)
    (hc : t+buffer ≤ -3*a+4*b) (hd : -4*a+5*b+buffer < 2*t+s)
    (hq : 0 < q) (e : Across q a b) (hf : Hot R t (2*t+s-1) a q)
    {z : ℤ} (hz : 2*q ∣ z-(-4*a+5*b)) (hz' : |z-(-4*a+5*b)| ≤ 65536)
    (hr : R z (-4*a+5*b)) : R a b := by
  have hh := buffer_large
  apply w.carry ha hb hab hl hu (by omega) (by omega)
  have ex : Across q (-3*a+4*b) (-4*a+5*b) := by
    unfold Across; rwa [show -4*a+5*b-(-3*a+4*b)-q = b-a-q by ring]
  have ey : 2*q ∣ -3*a+4*b-a := by
    obtain ⟨n,hn⟩ := e
    exact ⟨4*n+2,by rw [show 2*q*(4*n+2) = 4*(2*q*n)+4*q by ring,← hn]; ring⟩
  exact w.deck.front hq (by unfold Inside; omega) (by unfold Inside; omega)
    (by omega) ex (hf.move ey) hz hz' hr

end Watch
end Erdos195.Corner
