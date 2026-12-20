import Erdos195.CornerWing

/-!
# Repeated child phases force comparisons at the two tips of the first wing
-/

namespace Erdos195.Corner.Watch

open Direction

variable {R : RelationZ} {t s a b q g i : ℤ}

private theorem through (w : Watch R t s) (ha : -t-s ≤ a) (ha' : a ≤ -t)
    (hb : -9 ≤ b) (hb' : b < 0) (hq : q = 1 ∨ q = 2) (hg : g = 1 ∨ g = 2)
    (ea : Across q a i) (eb : Across g i b)
    (fa : Hot R t (2*t+s-1) a q) (fi : Hot R t (2*t+s-1) i g) : R a b := by
  have hh := buffer_large
  have ht := w.big
  have hs := w.lower
  have hu := w.upper
  let c := (-9*t)/20
  let m := c+(i-c)%4
  let f := fun j : ℤ => -4*a+5*(m+4*j)
  let h := fun j : ℤ => -4*(m+4*j)+5*b
  obtain ⟨j,hj,hj',⟨k,hk,hk',ef⟩,⟨n,hn,hn',eh⟩⟩ := w.stage.toLine.two w.stage.toLine
    (show Function.Injective f by intro x y; unfold f; omega)
    (show Function.Injective h by intro x y; unfold h; omega)
  let z := m+4*j
  have hz : -46*t ≤ 100*z ∧ 100*z ≤ -44*t ∧ z%4 = i%4 := by unfold z m c; omega
  have eq : 2*q ∣ z-i := by rcases hq with rfl|rfl <;> omega
  have eg : 2*g ∣ z-i := by rcases hg with rfl|rfl <;> omega
  have hx : R a z := by
    apply w.send ha (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (ea.add eq) fa (z := f k)
    · unfold f z; rcases hq with rfl|rfl <;> omega
    · unfold f z; exact abs_le.mpr ⟨by omega,by omega⟩
    · exact ef
  apply w.stage.trans hx
  apply w.send (b := b) (by omega) hb' (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (eb.symm.add eg).symm (fi.move eg) (z := h n)
  · unfold h z; rcases hg with rfl|rfl <;> omega
  · unfold h z; exact abs_le.mpr ⟨by omega,by omega⟩
  · exact eh

theorem at_left (w : Watch R t s) (ha : -t-s ≤ a) (ha' : a ≤ -t)
    (hb : -9 ≤ b) (hb' : b < 0) (hp : a%2 ≠ b%2)
    (f : Hot R t (2*t+s-1) a 1) (g : Hot R t (2*t+s-1) a 2) : R a b := by
  exact w.through (i := a+2) ha ha' hb hb' (.inr rfl) (.inl rfl)
    (by unfold Across; omega) (by unfold Across; omega) g (f.move (by omega))

theorem at_right (w : Watch R t s) (ha : -t-s ≤ a) (ha' : a ≤ -t)
    (hb : -9 ≤ b) (hb' : b < 0) (hp : a%2 ≠ b%2)
    (f : Hot R t (2*t+s-1) a 1) (g : Hot R t (2*t+s-1) (b-2) 2) : R a b := by
  exact w.through (i := b-2) ha ha' hb hb' (.inl rfl) (.inr rfl)
    (by unfold Across; omega) (by unfold Across; omega) f g

end Erdos195.Corner.Watch
