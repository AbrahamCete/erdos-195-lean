import Erdos195.ArmTrack
import Erdos195.ArmMass

/-!
# Sharp short-arm threshold

For a fixed bit j there is a four-free order on the whole five-t
interval with the three-block constraints and priority j on Y
exactly until the arm length reaches threshold t j. At that point
even the much weaker forward preference at large gaps is impossible.
-/

namespace Erdos195.Arm

namespace Build

variable {t b j x y z w : ℤ}

private theorem Setup.fast (h : Setup t b j) (e : x%2 = j) :
    (1 ≤ row t b j x ∧ row t b j x ≤ 2 ∧ -gate t j < x ∧ x < t) ∨
    (4 ≤ row t b j x ∧ row t b j x ≤ 5 ∧
      (x ≤ -gate t j ∨ gate t j-2*(1+j) ≤ x)) := by
  have H := h.track x
  rw [cutoff,ite_eq_left e] at H
  have := row_cases t b j x
  have := level_range t b j x
  obtain ⟨hl,hu,hm⟩ := gate_spec (t := t) h.bit h.bit'
  by_cases L : level t b j x ≤ 1
  · have := H.center L
    omega
  · have := H.out (by omega)
    omega

private theorem Setup.slow (h : Setup t b j) (hx : -2*t ≤ x) (e : x%2 ≠ j) :
    (row t b j x = 0 ∧ x < t) ∨
    (row t b j x = 3 ∧ -b < x ∧ x ≤ -(1+j)) ∨
    (6 ≤ row t b j x ∧ t ≤ x) := by
  have H := h.track x
  rw [cutoff,ite_eq_right e] at H
  have := row_cases t b j x
  have := level_range t b j x
  have hb := h.width.2.2.2
  have hj := h.bit
  have hj' := h.bit'
  rcases (by omega : level t b j x = 0 ∨ level t b j x = 1 ∨ 2 ≤ level t b j x) with L|L|L
  · have := H.center (by omega)
    omega
  · have := H.arm L
    omega
  · have := H.out L
    omega

theorem Setup.safe (h : Setup t b j) : Corner.Safe (order t b j) (-2*t) (3*t) := by
  intro x y z w hx _ hw hw' hz hf a c d
  by_cases e : x%2 = y%2
  · exact h.even hx hw hw' hz hf a c d e
  have P := mono a
  have Q := mono c
  have S := mono d
  obtain ⟨hb,hb',hs,_⟩ := h.width
  have hj := h.bit
  have hj' := h.bit'
  obtain ⟨hl,hu,_⟩ := gate_spec (t := t) hj hj'
  by_cases r : x%2 = j
  · have A := h.fast r
    have B := h.slow (x := y) (by omega) (by omega)
    have C := h.fast (x := z) (by omega)
    have D := h.slow hw (by omega)
    omega
  · have A := h.slow hx r
    have B := h.fast (x := y) (by omega)
    have C := h.slow (x := z) (by omega) (by omega)
    have D := h.fast (x := w) (by omega)
    omega

private theorem Setup.bands (h : Setup t b j) (x : ℤ) :
    (0 ≤ x → x < t → row t b j x ≤ 1) ∧
    (-b ≤ x → x < 0 → 2 ≤ row t b j x ∧ row t b j x ≤ 3) ∧
    (t ≤ x → 4 ≤ row t b j x ∧
      (x%2 = j → row t b j x ≤ 5) ∧ (x%2 ≠ j → 6 ≤ row t b j x)) := by
  have := row_cases t b j x
  have := level_range t b j x
  obtain ⟨hb,hb',_⟩ := h.width
  obtain ⟨hl,hu,_⟩ := gate_spec (t := t) h.bit h.bit'
  have : t ≤ cutoff t j x := by unfold cutoff; split <;> omega
  have A (a : 0 ≤ x) (k : x < t) : level t b j x = 0 := by
    unfold level layer; split_ifs <;> omega
  have B (a : -b ≤ x) (k : x < 0) : level t b j x = 1 := by
    unfold level layer; split_ifs <;> omega
  have C (a : t ≤ x) : 2 ≤ level t b j x := by
    unfold level layer; split_ifs <;> omega
  exact ⟨fun a k => by have := A a k; omega,fun a k => by have := B a k; omega,
    fun a => by have := C a; omega⟩

theorem Setup.realize (h : Setup t b j) :
    Frame (order t b j) t b ∧ Priority (order t b j) t j := by
  refine ⟨⟨line t b j,?_,?_,h.safe⟩,?_⟩
  · intro x y hx hx' hy hy'
    exact .inl (lt_of_le_of_lt ((h.bands x).1 hx hx')
      (by have := (h.bands y).2.1 hy hy'; omega))
  · intro x y hx hx' hy _
    have := (h.bands x).2.1 hx hx'
    have := (h.bands y).2.2 hy
    exact .inl (by omega)
  · intro x y hx _ hy _ e f
    have := ((h.bands x).2.2 hx).2.1 e
    have := ((h.bands y).2.2 hy).2.2 f
    exact .inl (by omega)

end Build

variable {t b j : ℤ}

theorem sharp_lower (hj : 0 ≤ j) (hj' : j ≤ 1) (ht : 32 ≤ t) (hb : b < threshold t j) :
    ∃ R, Frame R t b ∧ Priority R t j := by
  obtain ⟨h,p⟩ := Build.Setup.realize (t := t) (b := threshold t j-1) (j := j) ⟨ht,hj,hj',rfl⟩
  exact ⟨_,⟨h.toLine,fun x y a c d f => h.first x y a c (by omega) f,
    fun x y a c d f => h.next x y (by omega) c d f,h.free⟩,p⟩

theorem sharp (hj : 0 ≤ j) (hj' : j ≤ 1) (ht : 180 ≤ t) :
    (∃ R, Frame R t b ∧ Priority R t j) ↔ b < threshold t j := by
  refine ⟨?_,sharp_lower hj hj' (by omega)⟩
  rintro ⟨R,f,p⟩
  by_contra! h
  obtain ⟨c,d,l,m,u,e,e',_,hr⟩ := f.sharp_upper hj hj' ht h
  exact f.asymm (p c d l (by omega) (by omega) u e e') hr

theorem forward_iff (hj : 0 ≤ j) (hj' : j ≤ 1) (ht : 180 ≤ t) :
    (∃ R, Frame R t b ∧ ¬∃ c d, Flip R t j 0 c d) ↔ b < threshold t j := by
  constructor
  · rintro ⟨R,f,hn⟩
    exact lt_of_not_ge (fun h => hn (f.sharp_upper hj hj' ht h))
  · intro h
    obtain ⟨R,f,p⟩ := sharp_lower hj hj' (by omega) h
    refine ⟨R,f,?_⟩
    rintro ⟨c,d,l,m,u,e,e',_,hr⟩
    exact f.asymm (p c d l (by omega) (by omega) u e e') hr

end Erdos195.Arm
