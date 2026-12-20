import Erdos195.DeckLink

/-! # Reversing a comparison by forcing both outside edges -/

namespace Erdos195.Direction

variable {R : RelationZ} {L H a b q x y z : ℤ}

private theorem displace (e : Across q a b) : 2*q ∣ 2*a-b-b := by
  obtain ⟨i,hi⟩ := e
  exact ⟨-2*i-1,by rw [show 2*q*(-2*i-1) = -2*(2*q*i)-2*q by ring,← hi]; ring⟩

/-- Contrary spatial orientation. Both outside edges of the progression
are guaranteed by the increasing comparison lemma. -/
theorem Deck.backstep (w : Deck R L H) (hq : 0 < q)
    (hl : Inside L H (2*a-b)) (hu : Inside L H (2*b-a))
    (hab : a < b) (e : Across q a b) (hf : Hot R L H b q)
    (hx : 2*q ∣ x-(2*a-b)) (h₁ : |x-(2*a-b)| ≤ 65536) (hs : R (2*a-b) x)
    (hy : 2*q ∣ y-(2*b-a)) (h₂ : |y-(2*b-a)| ≤ 65536) (ht : R y (2*b-a)) :
    R b a := by
  have ha : Inside L H a := by unfold Inside at *; omega
  have hb : Inside L H b := by unfold Inside at *; omega
  have h₀ := w.back hq hl ha (by omega) (by unfold Across; rwa [show a-(2*a-b)-q = b-a-q by ring])
    (hf.move (displace e)) hx h₁ hs
  have h₃ := w.front hq hb hu (by omega) (by unfold Across; rwa [show 2*b-a-b-q = b-a-q by ring])
    hf hy h₂ ht
  apply (w.total hab.ne.symm).resolve_right
  have hh := buffer_large
  unfold Inside at hl hu
  have h := w.rising (2*a-b) (b-a) (by omega) (by omega) (by omega)
  rw [show 2*a-b+(b-a) = a by omega,show 2*a-b+2*(b-a) = b by omega,
    show 2*a-b+3*(b-a) = 2*b-a by omega] at h
  exact fun hr => h h₀ hr h₃

/-- Any earlier same-child neighbour exposes a slower class. -/
theorem Deck.slow (w : Deck R L H) (hl : L+buffer+1024 ≤ x) (hu : x+buffer+1024 ≤ H)
    (hb : |z-x| ≤ 1024) (he : 2*q ∣ z-x) (hr : R z x) :
    ∃ g : ℤ, 0 < g ∧ g ≤ 1024 ∧ 2*q ∣ g ∧ Hot R L H (x-g) g := by
  have hn : z ≠ x := by rintro rfl; exact w.asymm hr hr
  have hp := buffer_large
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  rcases lt_or_gt_of_ne hn with h|h
  · have hd : 2*q ∣ x-z := by
      obtain ⟨i,hi⟩ := he
      exact ⟨-i,by rw [mul_neg,← hi]; ring⟩
    exact ⟨x-z,by omega,by omega,hd,w.spread (by omega) (by omega)
      (by unfold Inside; omega) (by unfold Inside; omega) (by simpa using hr)⟩
  · have hs := w.either (a := x-(z-x)) (by omega) (by omega : 0 < z-x) (by omega)
    rw [show x-(z-x)+(z-x) = x by omega,show x-(z-x)+2*(z-x) = z by omega] at hs
    exact ⟨z-x,by omega,by omega,he,w.spread (by omega) (by omega)
      (by unfold Inside; omega) (by unfold Inside; omega)
      (by simpa using hs.resolve_right (w.asymm hr))⟩

end Erdos195.Direction
