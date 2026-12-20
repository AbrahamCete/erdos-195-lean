import Erdos195.DeckElbow

/-!
# Transport starting or ending exactly on the boundary

One inward reflection and the interior return suffice. There is no
requirement that x be even one position away from the boundary in the
first lemma, or that y have any positive right margin in the second.
-/

namespace Erdos195.Direction.Deck

variable {R : RelationZ} {L H x y z q : ℤ}

theorem enter (w : Deck R L H) (hq : 0 < q)
    (hx : L ≤ x) (hxy : 100000 ≤ y-x)
    (hl : 2*(L+buffer)+100000 ≤ x+y) (hu : 5*y-3*x+100000 ≤ 2*(H-buffer))
    (e : Across q x y) (hf : Hot R L H x q)
    (hz : 2*q ∣ z-y) (hb : |z-y| ≤ 1024) (hr : R z y) : R x y := by
  have hh := buffer_large
  have h : Across q y (2*y-x) := by
    unfold Across; rwa [show 2*y-x-y-q = y-x-q by ring]
  have hs := w.returning hq (by omega) (by omega) (by omega) h (hf.move (e.join h)) hz hb hr
  have he := w.either hx (by omega : 0 < y-x) (by omega)
  rw [show x+(y-x) = y by omega,show x+2*(y-x) = 2*y-x by omega] at he
  exact he.resolve_right (w.asymm hs)

theorem leave (w : Deck R L H) (hq : 0 < q)
    (hy : y ≤ H) (hxy : 100000 ≤ y-x)
    (hl : 2*(L+buffer)+100000 ≤ 5*x-3*y) (hu : x+y+100000 ≤ 2*(H-buffer))
    (e : Across q x y) (hf : Hot R L H x q)
    (hz : 2*q ∣ z-x) (hb : |z-x| ≤ 1024) (hr : R x z) : R x y := by
  have h : Across q (-y) (-x) := by unfold Across; rwa [show -x- -y-q = y-x-q by ring]
  have hf' : Hot (fun a b => R (-b) (-a)) (-H) (-L) (-y) q := by
    apply hf.dual.move
    obtain ⟨i,hi⟩ := e
    exact ⟨-i,by rw [mul_neg,← hi]; ring⟩
  have hz' : 2*q ∣ -z- -x := by
    obtain ⟨i,hi⟩ := hz
    exact ⟨-i,by rw [mul_neg,← hi]; ring⟩
  have he := w.dual.enter hq (by omega) (by omega) (by omega) (by omega) h hf' hz'
    (by rw [show -z- -x = -(z-x) by ring,abs_neg]; exact hb) (by simpa using hr)
  simpa using he

end Erdos195.Direction.Deck
