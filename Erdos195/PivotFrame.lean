import Erdos195.Prefix

/-!
# A finite two-lane test for a common endpoint of opposite demands

Each column has two distinct times. The lanes order old columns in
the same way. On an exposed pair the lane of its first term determines
whether the third column has to be marked or the fourth unmarked.
The frame only concerns the projected grid, not the original ranks.
-/

namespace Erdos195.Pivot

structure Frame where
  time : ℤ → ℕ → ℕ
  old : ℤ → Prop
  mark : ℤ → Prop
  inside : ∀ i, i.natAbs ≤ 12 → old i
  outside : ∀ i, 59 < i.natAbs → i.natAbs ≤ 295 → ¬old i
  distinct : ∀ i u j v, u ≤ 1 → v ≤ 1 → (i ≠ j ∨ u ≠ v) → time i u ≠ time j v
  start : ∀ i u v, i ≠ 0 → i.natAbs ≤ 59 → u ≤ 1 → v ≤ 1 → time 0 v < time i u
  prior : ∀ i u j v, i.natAbs ≤ 59 → j.natAbs ≤ 59 → u ≤ 1 → v ≤ 1 →
    time i u < time j v → old j → old i
  agree : ∀ i j, i.natAbs ≤ 59 → j.natAbs ≤ 59 →
    old i → old j → time i 0 < time j 0 → time i 1 < time j 1
  closed : ∀ i j, i.natAbs ≤ 59 → j.natAbs ≤ 59 → (2*j-i).natAbs ≤ 59 →
    time i 0 < time j 0 → time j 0 < time (2*j-i) 0 → old (2*j-i) →
      old (3*j-2*i) ∧ time (3*j-2*i) 0 < time (2*j-i) 0
  send : ∀ i j, i.natAbs ≤ 59 → j.natAbs ≤ 59 → i ≠ j → old j →
    time i 0 < time j 1 → ¬old (2*j-i) → ¬old (3*j-2*i) → mark (2*j-i)
  take : ∀ i j, i.natAbs ≤ 59 → j.natAbs ≤ 59 → i ≠ j → old j →
    time i 1 < time j 0 → ¬old (2*j-i) → ¬old (3*j-2*i) → ¬mark (3*j-2*i)

namespace Frame

variable (f : Frame)

def L (i : ℤ) (u : ℕ) (j : ℤ) (v : ℕ) := f.time i u ≤ f.time j v
def N (i : ℤ) := ¬f.old i
def U (i : ℤ) := ¬f.mark i

theorem rev {i j : ℤ} {u v : ℕ} (h : f.L i u j v → False) : f.L j v i u :=
  le_of_not_ge h

theorem rold {i : ℤ} (h : f.old i → False) : f.N i := h
theorem rN {i : ℤ} (h : f.N i → False) : f.old i := Classical.byContradiction h
theorem rmark {i : ℤ} (h : f.mark i → False) : f.U i := h
theorem rU {i : ℤ} (h : f.U i → False) : f.mark i := Classical.byContradiction h

theorem core (i : ℤ) (h : i.natAbs ≤ 12) : f.N i → False := fun hn => hn (f.inside i h)

theorem far (i : ℤ) (h : 59 < i.natAbs ∧ i.natAbs ≤ 295) : f.N i :=
  f.outside i h.1 h.2

theorem center (i : ℤ) (u v : ℕ) (h : i ≠ 0 ∧ i.natAbs ≤ 59 ∧ u ≤ 1 ∧ v ≤ 1) :
    f.L i u 0 v → False := fun hl => not_lt_of_ge hl (f.start i u v h.1 h.2.1 h.2.2.1 h.2.2.2)

theorem cycle (i : ℤ) (u : ℕ) (j : ℤ) (v : ℕ) (k : ℤ) (w : ℕ)
    (h : u ≤ 1 ∧ v ≤ 1 ∧ (i ≠ j ∨ u ≠ v)) :
    f.L i u j v → f.L j v k w → f.L k w i u → False :=
  fun h₁ h₂ h₃ => f.distinct i u j v h.1 h.2.1 h.2.2 (le_antisymm h₁ (le_trans h₂ h₃))

theorem down (i : ℤ) (u : ℕ) (j : ℤ) (v : ℕ)
    (h : i.natAbs ≤ 59 ∧ j.natAbs ≤ 59 ∧ u ≤ 1 ∧ v ≤ 1 ∧ i ≠ j) :
    f.L i u j v → f.old j → f.N i → False := by
  obtain ⟨hi,hj,hu,hv,hn⟩ := h
  exact fun hl ho hs => hs (f.prior i u j v hi hj hu hv
    (lt_of_le_of_ne hl (f.distinct i u j v hu hv (.inl hn))) ho)

theorem mono (i j : ℤ) (h : i.natAbs ≤ 59 ∧ j.natAbs ≤ 59 ∧ i ≠ j) :
    f.old i → f.old j → f.L i 0 j 0 → f.L j 1 i 1 → False :=
  fun hi hj hl hr => not_lt_of_ge hr (f.agree i j h.1 h.2.1 hi hj
    (lt_of_le_of_ne hl (f.distinct i 0 j 0 (by decide) (by decide) (.inl h.2.2))))

theorem close (i j k l : ℤ) (h : i.natAbs ≤ 59 ∧ j.natAbs ≤ 59 ∧ k.natAbs ≤ 59 ∧
    i ≠ j ∧ k = 2*j-i ∧ l = 3*j-2*i) :
    f.L i 0 j 0 → f.L j 0 k 0 → f.old k → f.old l ∧ f.time l 0 < f.time k 0 := by
  obtain ⟨hi,hj,hk,hn,rfl,rfl⟩ := h
  exact fun hl hr => f.closed i j hi hj hk
    (lt_of_le_of_ne hl (f.distinct i 0 j 0 (by decide) (by decide) (.inl hn)))
    (lt_of_le_of_ne hr (f.distinct j 0 _ 0 (by decide) (by decide) (.inl (by omega))))

theorem ap (i j k l : ℤ) (h : i.natAbs ≤ 59 ∧ j.natAbs ≤ 59 ∧ k.natAbs ≤ 59 ∧
    i ≠ j ∧ k = 2*j-i ∧ l = 3*j-2*i) :
    f.L i 0 j 0 → f.L j 0 k 0 → f.old k → f.L k 0 l 0 → False :=
  fun x y z w => not_lt_of_ge w (f.close i j k l h x y z).2

theorem escape (i j k l : ℤ) (h : i.natAbs ≤ 59 ∧ j.natAbs ≤ 59 ∧ k.natAbs ≤ 59 ∧
    i ≠ j ∧ k = 2*j-i ∧ l = 3*j-2*i ∧ 59 < l.natAbs ∧ l.natAbs ≤ 295) :
    f.L i 0 j 0 → f.L j 0 k 0 → f.old k → False := by
  obtain ⟨hi,hj,hk,hn,he,hf,hw⟩ := h
  exact fun x y z => f.far l hw (f.close i j k l ⟨hi,hj,hk,hn,he,hf⟩ x y z).1

theorem demand0 (i j k l : ℤ) (h : i.natAbs ≤ 59 ∧ j.natAbs ≤ 59 ∧ i ≠ j ∧
    k = 2*j-i ∧ l = 3*j-2*i) :
    f.old j → f.L i 0 j 1 → f.N k → f.N l → f.U k → False := by
  obtain ⟨hi,hj,hn,rfl,rfl⟩ := h
  exact fun x y z w q => q (f.send i j hi hj hn x
    (lt_of_le_of_ne y (f.distinct i 0 j 1 (by decide) (by decide) (.inl hn))) z w)

theorem demand1 (i j k l : ℤ) (h : i.natAbs ≤ 59 ∧ j.natAbs ≤ 59 ∧ i ≠ j ∧
    k = 2*j-i ∧ l = 3*j-2*i) :
    f.old j → f.L i 1 j 0 → f.N k → f.N l → f.mark l → False := by
  obtain ⟨hi,hj,hn,rfl,rfl⟩ := h
  exact fun x y z w q => f.take i j hi hj hn x
    (lt_of_le_of_ne y (f.distinct i 1 j 0 (by decide) (by decide) (.inl hn))) z w q

end Frame
end Erdos195.Pivot
