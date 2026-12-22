import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Five-site rank test: sign algebra

In a monotone-four-free window the product of the two outer
comparisons is determined by the two overlapping triples. This
lowers the number of coordinates in a squared discrepancy to three.
The labels may be coarse ranks; adjacent ties are charged separately.
-/

namespace Erdos195.Ripple
open Finset
noncomputable section

variable {α : Type*} [LinearOrder α]

/-- Comparison with zero on coarse ties. -/
def s (a b : α) : ℝ := if a < b then 1 else if b < a then -1 else 0

def tie (a b : α) : ℝ := if a = b then 1 else 0

theorem flip (a b : α) : s b a = -s a b := by
  rcases lt_trichotomy a b with h | h | h
  · simp [s,h,h.not_gt]
  · simp [s,h]
  · simp [s,h,h.not_gt]

theorem sign_ne {a b : α} (h : a ≠ b) : s a b = 1 ∨ s a b = -1 := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [s,h]
  · simp [s,h,h.not_gt]

theorem sign_mem (a b : α) : s a b = 1 ∨ s a b = -1 ∨ s a b = 0 := by
  by_cases h : a = b
  · simp [s,h]
  exact (sign_ne h).imp_right Or.inl

theorem sign_bound (a b : α) : |s a b| ≤ 1 := by
  rcases sign_mem a b with h|h|h <;> simp [h]

theorem tie_nn (a b : α) : 0 ≤ tie a b := by
  unfold tie
  split <;> norm_num

theorem tie_bound (a b : α) : |tie a b| ≤ 1 := by
  unfold tie
  split <;> norm_num

theorem cycle (a b c : α) :
    1 - tie a b ≤ -(s a b * s b c + s b c * s c a + s c a * s a b) := by
  rcases lt_trichotomy a b with ab | ab | ab
  · rcases lt_trichotomy b c with bc | bc | bc
    · have ac := ab.trans bc
      norm_num [s,tie,ab,ab.ne,bc,ac,ac.not_gt]
    · subst c; norm_num [s,tie,ab,ab.ne,ab.not_gt]
    · rcases lt_trichotomy c a with ca|ca|ca
      · norm_num [s,tie,ab,ab.ne,bc,bc.not_gt,ca]
      · subst c; norm_num [s,tie,ab,ab.ne,ab.not_gt]
      · norm_num [s,tie,ab,ab.ne,bc,bc.not_gt,ca,ca.not_gt]
  · subst b
    rw [flip a c]
    have hh : s a a = 0 := by simp [s]
    simp [hh,tie,mul_self_nonneg]
  · rcases lt_trichotomy c b with bc | bc | bc
    · have ac := bc.trans ab
      norm_num [s,tie,ab,ab.ne',ab.not_gt,bc,bc.not_gt,ac]
    · subst c; norm_num [s,tie,ab,ab.ne',ab.not_gt]
    · rcases lt_trichotomy c a with ca|ca|ca
      · norm_num [s,tie,ab,ab.ne',ab.not_gt,bc,ca]
      · subst c; norm_num [s,tie,ab,ab.ne',ab.not_gt]
      · norm_num [s,tie,ab,ab.ne',ab.not_gt,bc,ca,ca.not_gt]

/-- Both directions are forbidden, with strict comparisons only. -/
def Free (a b c d : α) : Prop :=
  ¬ (a < b ∧ b < c ∧ c < d) ∧ ¬ (d < c ∧ c < b ∧ b < a)

def residue (x y z : ℝ) : ℝ :=
  x^2 + z^2 + 2*(x*y + y*z + x*z)

theorem residue_eq {a b c d : α} (f : Free a b c d)
    (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) :
    residue (s a b) (s b c) (s c d) = 0 := by
  rcases lt_or_gt_of_ne ab with h|h <;>
    rcases lt_or_gt_of_ne bc with i|i <;>
    rcases lt_or_gt_of_ne cd with j|j
  · exact (f.1 ⟨h,i,j⟩).elim
  all_goals first | exact (f.2 ⟨j,i,h⟩).elim |
    norm_num [s,residue,h,i,j,h.not_gt,i.not_gt,j.not_gt]

theorem residue_le (a b c d : α) : residue (s a b) (s b c) (s c d) ≤ 8 := by
  have B (x y z t : α) : s x y * s z t ≤ 1 :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      simpa using mul_le_mul (sign_bound x y) (sign_bound z t) (abs_nonneg _) (by norm_num))
  unfold residue
  linarith only [B a b a b, B c d c d, B a b b c, B b c c d, B a b c d]

end
end Erdos195.Ripple
