import Erdos195.MantissaOrder

/-!
# Certifying rectangles of strict comparisons

Uniform separation of the two grades after division by `4^n` certifies
all comparisons between two radial intervals, on either side. The
condition on the second interval allows the first one to include zero.
-/

namespace Erdos195.Mantissa

def grade (m : ℕ) := 32*tier m + slot (cell m)

private theorem grade_lt {x y : ℤ} (h : grade (mag x) < grade (mag y)) :
    stamp x < stamp y := by
  have ha := cell_lt (mag x)
  have hb := cell_lt (mag y)
  unfold stamp ticket signBit
  unfold grade at h
  split_ifs <;> omega

private theorem scale_grade (n : ℕ) (x y : ℤ)
    (hy : 16 ≤ mag y / 4^n) (h : grade (mag x / 4^n) < grade (mag y / 4^n)) :
    stamp x < stamp y := by
  induction n generalizing x y with
  | zero =>
    simp only [pow_zero, Nat.div_one] at h
    exact grade_lt h
  | succ n ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at hy
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
    have hu := Nat.div_le_self (mag y / 4) (4^n)
    have hl : 64 ≤ mag y := by omega
    by_cases hx : 64 ≤ mag x
    · have he := ih (x/4) (y/4) (by rwa [mag_div]) (by rwa [mag_div, mag_div])
      rw [stamp_div hx, stamp_div hl]
      omega
    · apply stamp_lt_of_tier
      exact lt_of_lt_of_le ((next_tier _).mpr (by omega)) (not_lt.mp (mt (next_tier _).mp
        (not_lt.mpr hl)))

theorem mag_expand (x : ℤ) (n : ℕ) : mag (expand x) / 4^(3+n) = mag x / 4^n := by
  have he : mag (expand x) / 4^3 = mag x := by
    unfold expand mag
    split_ifs <;> omega
  rw [pow_add, ← Nat.div_div_eq_div_mul, he]

def Both (x y : ℤ) : Prop :=
  orderKey x < orderKey y ∧ orderKey (-1-x) < orderKey (-1-y)

theorem mag_mirror (x : ℤ) : mag (-1-x) = mag x := by unfold mag; split_ifs <;> omega

theorem grade_pair (n : ℕ) {x y : ℤ} (hy : 16 ≤ mag y / 4^n)
    (h : grade (mag x / 4^n) < grade (mag y / 4^n)) : Both x y := by
  constructor
  · exact raw_lt (scale_grade (3+n) _ _ (by rwa [mag_expand]) (by rwa [mag_expand, mag_expand]))
  · exact raw_lt (scale_grade (3+n) _ _ (by rwa [mag_expand, mag_mirror])
      (by rwa [mag_expand, mag_expand, mag_mirror, mag_mirror]))

/-- An elementary rectangle test on the small table only. -/
abbrev Band (l u r v z : ℕ) : Prop :=
  16 ≤ r ∧ (∀ i : Fin (u-l), grade (l+i.val) < z) ∧ (∀ j : Fin (v-r), z ≤ grade (r+j.val))

theorem band (n : ℕ) (l u r v z : ℕ) (h : Band l u r v z) {x y : ℤ}
    (hx : l*4^n ≤ mag x ∧ mag x < u*4^n)
    (hy : r*4^n ≤ mag y ∧ mag y < v*4^n) : Both x y := by
  have hp : (0:ℕ) < 4^n := by positivity
  have ha := (Nat.le_div_iff_mul_le hp).mpr hx.1
  have hb := (Nat.div_lt_iff_lt_mul hp).mpr hx.2
  have hc := (Nat.le_div_iff_mul_le hp).mpr hy.1
  have hd := (Nat.div_lt_iff_lt_mul hp).mpr hy.2
  apply grade_pair n (h.1.trans hc)
  have hl := h.2.1 ⟨mag x/4^n-l, by omega⟩
  have hr := h.2.2 ⟨mag y/4^n-r, by omega⟩
  simp only [Nat.add_sub_of_le ha, Nat.add_sub_of_le hc] at hl hr
  exact hl.trans_le hr

def Twin (x h : ℤ) : Prop :=
  Both x (x+h) ∧ Both (x+h) (x+2*h) ∧ Both (x+2*h) (x+3*h)

end Erdos195.Mantissa
