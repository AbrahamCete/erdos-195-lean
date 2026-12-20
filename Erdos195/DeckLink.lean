import Erdos195.LoadedDeck

/-! # Comparisons and propagation on a synchronized deck -/

namespace Erdos195.Direction

/-- Opposite children at mesh q. -/
def Across (q a b : ℤ) := 2*q ∣ b-a-q

variable {R : RelationZ} {L H x y z q : ℤ}

theorem Across.symm (e : Across q x y) : Across q y x := by
  obtain ⟨i,hi⟩ := e
  exact ⟨-i-1,by rw [mul_sub,mul_neg,mul_one,← hi]; ring⟩

theorem Across.add (e : Across q x y) (f : 2*q ∣ z-y) : Across q x z := by
  obtain ⟨i,hi⟩ := e
  obtain ⟨j,hj⟩ := f
  exact ⟨i+j,by rw [mul_add,← hi,← hj]; ring⟩

theorem Across.join (e : Across q x y) (f : Across q y z) : 2*q ∣ z-x := by
  obtain ⟨i,hi⟩ := e
  obtain ⟨j,hj⟩ := f
  exact ⟨i+j+1,by rw [mul_add,mul_add,mul_one,← hi,← hj]; ring⟩

theorem Across.edge (e : Across q x y) : 2*q ∣ y-q-x := by
  rwa [show y-q-x = y-x-q by ring]

private theorem odd (e : Across q x y) (hq : 0 < q) (hxy : x < y) :
    ∃ n : ℤ, 0 < n ∧ n%2 = 1 ∧ y = x+q*n := by
  obtain ⟨i,hi⟩ := e
  have he : q*(2*i+1) = y-x := by rw [show q*(2*i+1) = 2*q*i+q by ring,← hi]; ring
  exact ⟨2*i+1,pos_of_mul_pos_right (show 0 < q*(2*i+1) by omega) hq.le,
    by omega,by omega⟩

private theorem close (h : |z-y| ≤ 65536) : 4* |z-y| *Tunnel.pad ≤ buffer := by
  unfold buffer Corner.width Tunnel.pad
  omega

theorem Deck.front (w : Deck R L H) (hq : 0 < q) (hx : Inside L H x)
    (hy : Inside L H y) (hxy : x < y) (e : Across q x y) (hf : Hot R L H x q)
    (he : 2*q ∣ z-y) (hb : |z-y| ≤ 65536) (hr : R z y) : R x y := by
  obtain ⟨n,hn,hp,eq⟩ := odd e hq hxy
  have h := le_mul_of_one_le_right hq.le (show 1 ≤ n by omega)
  have hc := close hb
  obtain ⟨i,hi⟩ := he
  unfold Inside at hx hy
  exact Tunnel.chord w.toWindow hq hn hp eq (show (2*i)%2 = 0 by omega)
    (by rw [show q*(2*i) = 2*q*i by ring]; omega) (by omega) (by omega)
    (hf x hx (by unfold Inside; omega) (by simp)) hr

theorem Deck.back (w : Deck R L H) (hq : 0 < q) (hx : Inside L H x)
    (hy : Inside L H y) (hxy : x < y) (e : Across q x y) (hf : Hot R L H x q)
    (he : 2*q ∣ z-x) (hb : |z-x| ≤ 65536) (hr : R x z) : R x y := by
  obtain ⟨n,hn,hp,eq⟩ := odd e hq hxy
  have h := le_mul_of_one_le_right hq.le (show 1 ≤ n by omega)
  have hc := close hb
  obtain ⟨i,hi⟩ := he
  unfold Inside at hx hy
  exact Tunnel.reverse_chord w.toWindow hq hn hp eq (show (2*i)%2 = 0 by omega)
    (by rw [show q*(2*i) = 2*q*i by ring]; omega) (by omega) (by omega)
    hr (by simpa using hf (y-q) (by unfold Inside; omega) (by simpa [Inside]) e.edge)

end Erdos195.Direction
