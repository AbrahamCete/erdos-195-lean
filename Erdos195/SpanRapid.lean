import Erdos195.SpanArch

/-! # What near-linear progress would imply on a constitutive strip -/

namespace Erdos195.Span
open Finset

structure Rapid where
  p : Clock
  m : ℤ
  n : ℤ
  t : ℤ
  s : ℤ
  c : ℤ
  j : ℤ
  good : ℤ → Prop
  board : Arch p m n good
  charts : Charts p m n t s good
  width : m = 4096*s
  large : 0 < s
  stride : 64 ≤ j
  first : wt (early p m 0 t) = 0
  last : wt (early p m n t) = m
  loss : ∀ i k, 0 ≤ i → i ≤ k → k ≤ n → good i → good k → 16 * gain p m k i t < s
  flow : ∀ i k u, 0 ≤ i → i ≤ k → k ≤ n → good i → good k →
    4 * (wt (early p m k u) - wt (early p m i u) -
      (wt (early p m k t) - wt (early p m i t))) < s
  clear : ∀ a i : ℤ, -900 ≤ a → a ≤ 900 → c+a*j-24 ≤ i → i ≤ c+a*j+24 → good i
  sample : ∀ a i : ℤ, -900 ≤ a → a ≤ 900 → c+a*j-24 ≤ i → i ≤ c+a*j+24 →
    0 ≤ i ∧ i ≤ n ∧
    4*((2048+a)*s - wt (early p m i t)) < s ∧
    4*(wt (early p m i t) - (2048+a)*s) < s

namespace Rapid

variable (w : Rapid)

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

theorem point_of_lane (w : Rapid) (a : ℤ) (hx : x ∈ row w.m) :
    w.Point a (w.axis a*w.m+x) := by
  rw [mem_row] at hx
  unfold Point; omega

theorem Zone.in_grid (h : w.Zone a x) (ha : -900 ≤ a) (ha' : a ≤ 900) :
    Inside w.m w.n x := by
  have hl := (w.sample a (w.axis a-24) ha ha' le_rfl (by unfold axis; omega)).1
  have hu := (w.sample a (w.axis a+24) ha ha' (by unfold axis; omega) le_rfl).2.1
  have hm := w.pos
  have h₁ := mul_nonneg hl hm.le
  have h₂ := mul_le_mul_of_nonneg_right hu hm.le
  rw [sub_mul] at h₁
  rw [add_mul] at h₂
  unfold Inside; rw [add_mul,one_mul]; unfold Zone at h; omega

theorem Zone.close (h : w.Zone a x) (ha : -900 ≤ a) (ha' : a ≤ 900) :
    Close w.m w.n (w.axis a*w.m-32*w.m) x := by
  have hm := w.pos
  refine ⟨h.in_grid ha ha',?_⟩
  unfold Zone at h; omega

theorem cut_sub (w : Rapid) (i : ℤ) : w.cut i ⊆ row w.m := early_sub _ _ _ _

theorem cut_small (w : Rapid) (i : ℤ) : wt (w.cut i) ≤ w.m :=
  (wt_mono (w.cut_sub i)).trans (wt_row w.pos.le).le

theorem clear_axis (w : Rapid) (ha : -900 ≤ a) (ha' : a ≤ 900) :
    w.good (w.axis a) := w.clear a _ ha ha' (by unfold axis;omega) (by unfold axis;omega)

end Rapid
end Erdos195.Span
