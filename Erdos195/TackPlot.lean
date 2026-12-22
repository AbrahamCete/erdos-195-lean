import Erdos195.SpanReverse

/-! # A six-row test with fixed exterior points

A unit of the counter is one 4096th of the width. We tolerate a loss of
three units over any interval and error two at each of the sampled rows.
Neither a common lane order nor a priority rule is an input.
-/

namespace Erdos195.Tack
open Erdos195.Span

structure Plot where
  p : Clock
  m : ℤ
  n : ℤ
  t : ℤ
  s : ℤ
  c : ℤ
  j : ℤ
  good : ℤ → Prop
  board : Arch p m n good
  charts : Charts p m n t s good 2
  width : m = 4096*s
  large : 0 < s
  stride : 64 ≤ j
  loss : ∀ i k, 0 ≤ i → i ≤ k → k ≤ n → good i → good k → gain p m k i t ≤ 3*s
  flow : ∀ i k u, 0 ≤ i → i ≤ k → k ≤ n → good i → good k →
    wt (early p m k u) - wt (early p m i u) -
      (wt (early p m k t) - wt (early p m i t)) ≤ 3*s
  clear : ∀ a i : ℤ, -1000 ≤ a → a ≤ 1000 → c+a*j-24 ≤ i → i ≤ c+a*j+24 → good i
  sample : ∀ a i : ℤ, -1000 ≤ a → a ≤ 1000 → c+a*j-24 ≤ i → i ≤ c+a*j+24 →
    0 ≤ i ∧ i ≤ n ∧
    (2048+a)*s - wt (early p m i t) ≤ 2*s ∧
    wt (early p m i t) - (2048+a)*s ≤ 2*s

namespace Plot

variable (w : Plot)

def axis (a : ℤ) := w.c+a*w.j

def cut (i : ℤ) := early w.p w.m i w.t

def Zone (a x : ℤ) := w.axis a*w.m-20*w.m ≤ x ∧ x < w.axis a*w.m+20*w.m

def Point (a x : ℤ) := w.axis a*w.m ≤ x ∧ x < w.axis a*w.m+w.m

def Floor (a x : ℤ) := w.Point a x ∧ w.t ≤ w.p x ∧
  ∀ y, w.Point a y → w.t ≤ w.p y → w.p x ≤ w.p y

def Roof (a x : ℤ) := w.Point a x ∧ w.p x < w.t ∧
  ∀ y, w.Point a y → w.p y < w.t → w.p y ≤ w.p x

theorem pos : 0 < w.m := w.board.pos

variable {w} {a b d x y i k : ℤ}

theorem point_zone (h : w.Point a x) : w.Zone a x := by
  have := w.pos
  unfold Zone; unfold Point at h; omega

theorem Point.lane (h : w.Point a x) : ∃ r ∈ row w.m, x = w.axis a*w.m+r := by
  unfold Point at h
  exact ⟨x-w.axis a*w.m,mem_row.mpr (by omega),by omega⟩

theorem point_of_lane (w : Plot) (a : ℤ) (hx : x ∈ row w.m) :
    w.Point a (w.axis a*w.m+x) := by
  rw [mem_row] at hx
  unfold Point; omega

theorem Zone.in_grid (h : w.Zone a x) (ha : -1000 ≤ a) (ha' : a ≤ 1000) :
    Inside w.m w.n x := by
  have hl := (w.sample a (w.axis a-24) ha ha' le_rfl (by unfold axis; omega)).1
  have hu := (w.sample a (w.axis a+24) ha ha' (by unfold axis; omega) le_rfl).2.1
  have hm := w.pos
  have h₁ := mul_nonneg hl hm.le
  have h₂ := mul_le_mul_of_nonneg_right hu hm.le
  rw [sub_mul] at h₁
  rw [add_mul] at h₂
  unfold Inside; rw [add_mul,one_mul]; unfold Zone at h; omega

theorem Zone.close (h : w.Zone a x) (ha : -1000 ≤ a) (ha' : a ≤ 1000) :
    Close w.m w.n (w.axis a*w.m-32*w.m) x := by
  have hm := w.pos
  refine ⟨h.in_grid ha ha',?_⟩
  unfold Zone at h; omega

theorem cut_sub (w : Plot) (i : ℤ) : w.cut i ⊆ row w.m := early_sub _ _ _ _

theorem clear_axis (w : Plot) (ha : -1000 ≤ a) (ha' : a ≤ 1000) :
    w.good (w.axis a) := w.clear a _ ha ha' (by unfold axis;omega) (by unfold axis;omega)

end Plot
end Erdos195.Tack
