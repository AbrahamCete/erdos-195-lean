import Erdos195.CoveAim

/-! # A uniform contraction of mixed odd chords -/

namespace Erdos195.Cove
open Erdos195.Gale Finset

variable {p : Ranking} {T : ℕ} {l r v a b x y d s m : ℤ}

private theorem sort (hx : stripe p T x = v) (hy : stripe p T y = v)
    (ho : x%2 ≠ y%2) (gx : Inside l r x) (gy : Inside l r y)
    (e : 4*|x-y| ≤ 3*d) :
    ∃ i j : ℤ, Fault p T v i j ∧ l ≤ i ∧ j ≤ r ∧ 4*(j-i) ≤ 3*d := by
  unfold Inside at gx gy
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (by omega : 0 ≤ x-y)] at e
    exact ⟨y,x,⟨by omega,ho.symm,hy,hx⟩,gy.1,gx.2,e⟩
  rw [abs_of_nonpos (by omega : x-y ≤ 0)] at e
  exact ⟨x,y,⟨by omega,ho,hx,hy⟩,gx.1,gy.2,by omega⟩

private theorem hop (w : Field p T l r) (hd : 32 ≤ d) (ho : d%2=1)
    (hs : s=1 ∨ s= -1) (hx : stripe p T x = v)
    (hl : l+52*d ≤ x) (hr : x+52*d ≤ r) (h : Return p T x (d*s) m) :
    ∃ i j : ℤ, Fault p T v i j ∧ x-20*d ≤ i ∧ j ≤ x+20*d ∧ 4*(j-i) ≤ 3*d := by
  have hw : Field (sub p x s) T (-32*d) (52*d) := by
    apply w.line (by omega)
    · rcases hs with rfl|rfl <;> unfold Inside <;> simp only [mul_one,mul_neg_one] <;> omega
    · rcases hs with rfl|rfl <;> unfold Inside <;> simp only [mul_one,mul_neg_one] <;> omega
  have hg : Return (sub p x s) T 0 d m := by
    have eq : sub (sub p x s) 0 d = sub p x (d*s) := by
      ext k
      simp only [sub,zero_add,mul_assoc]
    simpa only [Return,eq] using h
  have big := mul_le_mul_of_nonneg_right h.2.1 (by omega : 0 ≤ d)
  obtain ⟨i,z,hi,hu,oi,oz,ez,e⟩ := aim hw hd ho (by omega) (by omega) hg
  have min := mul_le_mul_of_nonneg_right (show 1 ≤ i by omega) (by omega : 0 ≤ d)
  have max := mul_le_mul_of_nonneg_right (show i+1 ≤ m by omega) (by omega : 0 ≤ d)
  rw [add_mul] at max
  have dist := abs_le.mp (show |z-i*d| ≤ 3*d/4 by omega)
  have oi' : (i*d)%2=1 := by rw [Int.mul_emod,oi,ho];decide
  have g : paint p T x ≠ paint p T (x+i*d*s) := by
    simpa only [paint.sub,zero_mul,zero_add,add_zero,mul_assoc] using hg.2.2.2.middle i hi hu
  simp only [paint.sub,zero_mul,add_zero] at ez
  have h₀ : (x+i*d*s)%2 ≠ x%2 := by
    rcases hs with rfl|rfl <;> simp only [mul_one,mul_neg_one] <;> omega
  have h₁ : (x+z*s)%2 = x%2 := by
    rcases hs with rfl|rfl <;> simp only [mul_one,mul_neg_one] <;> omega
  have hz : stripe p T (x+z*s) = v := by unfold stripe at *;omega
  have ht := ((stripe_eq h₀).mpr g.symm).trans hx
  refine sort hz ht (by omega) ?_ ?_ ?_
  · rcases hs with rfl|rfl <;> unfold Inside <;> simp only [mul_one,mul_neg_one] <;> omega
  · rcases hs with rfl|rfl <;> unfold Inside <;> simp only [mul_one,mul_neg_one] <;> omega
  · rw [add_sub_add_left_eq_sub,←sub_mul,abs_mul]
    rcases hs with rfl|rfl <;> simpa using e

private theorem large (w : Field p T l r) (h : Fault p T v a b)
    (hd : 32 ≤ b-a) (lo : l ≤ a-52*(b-a)) (hi : b+52*(b-a) ≤ r) :
    ∃ i j : ℤ, Fault p T v i j ∧ a-20*(b-a) ≤ i ∧ j ≤ b+20*(b-a) ∧
      4*(j-i) ≤ 3*(b-a) := by
  let d := b-a
  have ho : d%2=1 := by have := h.odd;unfold d;omega
  have e : a+d=b := by unfold d;omega
  have eq := (stripe_eq h.odd).mp (h.left.trans h.right.symm)
  have he : paint p T a ≠ paint p T (a+d) := by rwa [e]
  have hl : Inside l r (a+(-19)*d) := by unfold Inside;omega
  have hr : Inside l r (a+20*d) := by unfold Inside;omega
  rcases w.cliff (by omega : d ≠ 0) hl hr he with f|f
  · obtain ⟨m,hm⟩ := w.returning (by omega : d ≠ 0) (by unfold Inside;omega) hr he f
    obtain ⟨i,j,g,u,z,v'⟩ := hop w hd ho (Or.inl rfl) h.left
      (by omega) (by omega) (m := m) (by rwa [mul_one])
    exact ⟨i,j,g,by omega,by omega,v'⟩
  · rw [e] at f
    have hb : paint p T b ≠ paint p T (b+ -d) := by rwa [show b+ -d=a by omega,ne_comm]
    obtain ⟨m,hm⟩ := w.returning (by omega : -d ≠ 0) (by unfold Inside;omega)
      (by unfold Inside;omega) hb f
    obtain ⟨i,j,g,u,z,v'⟩ := hop w hd ho (Or.inr rfl) h.right
      (by omega) (by omega) (m := m) (by rwa [mul_neg_one])
    exact ⟨i,j,g,by omega,by omega,v'⟩

/-- The long case actually saves a quarter. On the bounded base
range we retain the weaker uniform saving of a sixteenth. -/
theorem contract (w : Field p T l r) (h : Fault p T v a b)
    (hd : 1 < b-a) (lo : l+52*(b-a) ≤ a) (hi : b+52*(b-a) ≤ r) :
    ∃ i j : ℤ, Fault p T v i j ∧ a-20*(b-a) ≤ i ∧ j ≤ b+20*(b-a) ∧
      16*(j-i) ≤ 15*(b-a) := by
  by_cases e : 32 ≤ b-a
  · obtain ⟨i,j,g,u,z,t⟩ := large w h e (by omega) hi
    exact ⟨i,j,g,u,z,by omega⟩
  obtain ⟨i,j,g,u,z,t⟩ := w.shorten h hd (by omega) (by omega)
  have := t.drop
  have h₀ : (b-a)%2=1 := by have := h.odd;omega
  have h₁ : (j-i)%2=1 := by have := g.odd;omega
  have he : j-i ≤ b-a-2 := by omega
  exact ⟨i,j,g,u,z,by omega⟩

end Erdos195.Cove
