import Erdos195.ArmOrder

/-!
# Single-parity progressions

The middle two points of a chronological four cannot be in the far
layer. Geometry and binary cancellation leave just one pattern, with
two points in E followed by one in X and one outside. At the sharp
threshold minus one, its only possible second point is the anchor.
-/

namespace Erdos195.Arm.Build

structure Setup (t b j : ℤ) : Prop where
  size : 32 ≤ t
  bit : 0 ≤ j
  bit' : j ≤ 1
  bound : b = threshold t j-1

structure Track (t b m x l : ℤ) : Prop where
  low : 0 ≤ l
  high : l ≤ 3
  center : l ≤ 1 → -m < x ∧ x < t
  arm : l = 1 → -b ≤ x ∧ x < 0
  out : 2 ≤ l → x ≤ -m ∨ t ≤ x
  far : l = 2 → x ≤ -2*m+b ∨ 2*t ≤ x
  near : l = 3 → -2*m+b < x ∧ x < 2*t

variable {t b j x y z w p q r s m : ℤ}

theorem Setup.width (h : Setup t b j) : 0 < b ∧ 2*b < t ∧
    2*gate t j-3*b ≥ t-3 ∧ b%2 = j := by
  obtain ⟨hl,hu,_⟩ := gate_spec (t := t) h.bit h.bit'
  obtain ⟨hp,hq,hr⟩ := threshold_spec t j
  obtain ⟨ht,hj,hj',hb⟩ := h
  rw [← show b+1 = threshold t j by omega,Int.add_emod] at hr
  rcases Int.emod_two_eq_zero_or_one b with h|h <;> rw [h] at hr <;> omega

theorem Setup.track (h : Setup t b j) (x : ℤ) :
    Track t b (cutoff t j x) x (level t b j x) := by
  obtain ⟨hl,hu,_⟩ := gate_spec (t := t) h.bit h.bit'
  obtain ⟨hp,hq,_⟩ := h.width
  have hm : t ≤ cutoff t j x := by unfold cutoff; split <;> omega
  unfold level layer
  split_ifs <;> constructor <;> omega

private theorem pattern (hb' : 2*b < t) (hm : t ≤ m)
    (hw : -2*t ≤ w) (hw' : w < 3*t)
    (hz : z = 2*y-x) (hf : w = 2*z-y)
    (A : Track t b m x p) (B : Track t b m y q)
    (C : Track t b m z r) (D : Track t b m w s)
    (a : p ≤ q) (c : q ≤ r) (d : r ≤ s)
    (abc : p = q → q = r → False) (bcd : q = r → r = s → False)
    (both : p = q → r = s → p%2 = s%2) : p = 0 ∧ q = 0 ∧ r = 1 ∧ 2 ≤ s := by
  have hp := A.low
  have hs := D.high
  have leap₁ (k : p ≤ 1) (l : q = 2) : False := by
    have := A.center k
    have := B.far l
    omega
  have leap₂ (k : q ≤ 1) (l : r = 2) : False := by
    have := B.center k
    have := C.far l
    omega
  have ng : p ≠ q ∨ q ≠ r := by by_contra! h; exact abc h.1 h.2
  have nh : q ≠ r ∨ r ≠ s := by by_contra! h; exact bcd h.1 h.2
  have ni : p ≠ q ∨ r ≠ s ∨ p%2 = s%2 := by by_contra! h; exact h.2.2 (both h.1 h.2.1)
  have hq : q ≤ 1 := by
    by_contra! h
    have qe : q = 2 := by omega
    have pe : p = 2 := by have : ¬p ≤ 1 := fun k => leap₁ k qe; omega
    have re : r = 3 := by omega
    have := both (by omega) (by omega)
    omega
  have hr : r ≤ 1 := by
    by_contra! h
    have : r ≠ 2 := leap₂ hq
    have re : r = 3 := by omega
    have se : s = 3 := by omega
    have qe : q = 1 := by omega
    have := B.arm qe
    have := C.out (by omega)
    have := D.near se
    omega
  have re : r = 1 := by omega
  have qe : q = 0 := by
    by_contra! h
    have := B.arm (by omega)
    have := C.arm re
    have := D.out (by omega)
    omega
  exact ⟨by omega,qe,re,by omega⟩

theorem Setup.even (h : Setup t b j)
    (hx : -2*t ≤ x) (hw : -2*t ≤ w) (hw' : w < 3*t)
    (hz : z = 2*y-x) (hf : w = 2*z-y)
    (a : order t b j x y) (c : order t b j y z) (d : order t b j z w)
    (e : x%2 = y%2) : False := by
  have e' : y%2 = z%2 := by omega
  have e'' : z%2 = w%2 := by omega
  have p := levels a e
  have q := levels c e'
  have r := levels d e''
  have abc (g : level t b j x = level t b j y) (k : level t b j y = level t b j z) : False :=
    clean (same a e g) (by rw [g]; exact same c e' k) hz
  have bcd (g : level t b j y = level t b j z) (k : level t b j z = level t b j w) : False :=
    clean (same c e' g) (by rw [g]; exact same d e'' k) hf
  have both (g : level t b j x = level t b j y) (k : level t b j z = level t b j w) :
      level t b j x%2 = level t b j w%2 := by
    rw [← k]
    exact not_not.mp (clash (same a e g) (same d e'' k) hz hf)
  obtain ⟨_,hb',hs,hj⟩ := h.width
  obtain ⟨hl,hu,hm⟩ := gate_spec (t := t) h.bit h.bit'
  have A := h.track x
  have B := h.track y
  have C := h.track z
  have D := h.track w
  have me : cutoff t j y = cutoff t j x := by unfold cutoff; rw [e]
  have me' : cutoff t j z = cutoff t j x := by unfold cutoff; rw [e,e']
  have me'' : cutoff t j w = cutoff t j x := by unfold cutoff; rw [e,e',e'']
  rw [me] at B
  rw [me'] at C
  rw [me''] at D
  have mh : t ≤ cutoff t j x := by unfold cutoff; split <;> omega
  obtain ⟨p₀,q₀,r₁,s₂⟩ := pattern hb' mh hw hw' hz hf A B C D p q r abc bcd both
  have h₀ := A.center (by omega)
  have h₁ := C.arm r₁
  have h₂ := D.out s₂
  have h₃ := same a e (p₀.trans q₀.symm)
  rw [p₀] at h₃
  have eq : y = gate t j-2*b := by
    unfold cutoff at h₂
    split at h₂ <;> omega
  rw [eq] at h₃
  exact first h₃

end Erdos195.Arm.Build
