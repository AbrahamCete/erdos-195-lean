import Erdos195.SurfDensity

/-! # A finite maximal inequality for stopping budgets

If a mask succeeds within `h` extra bits, the conditional share
at the original resolution is at least `2⁻ʰ`. Stop at the first
such resolution. Enlarging the mask in this way costs at most `2ʰ`.
-/

namespace Erdos195.Surf
open Erdos195.Span Finset

namespace Stop

def halo (Z : Stop) (C : ℝ) : Stop where
  mark n x := ∃ i ≤ n, 1 ≤ C*(Z.part i x).size
  tile _ := by
    rintro x y h ⟨i,hi,hu⟩
    exact ⟨i,hi,by rwa [←part_move (Z := Z) ((pow_dvd_pow _ hi).trans h)]⟩
  grow h := fun ⟨i,hi,hu⟩ => ⟨i,hi.trans h,hu⟩

variable {Z : Stop} {C : ℝ} {k i j h n : ℕ} {a r x : ℤ}

private theorem first (Z : Stop) (x : ℤ) : (Z.part 0 x).size = Z.size := by
  rw [part_move (r := 0) (by simp),part_zero]

private theorem open_part (h : C*Z.size < 1) (r : ℤ) :
    (Z.halo C).part 1 r = (Z.part 1 r).halo C := by
  apply ext
  intro i x
  simp only [part_mark,halo,part_more]
  constructor
  · rintro ⟨j,hj,hc⟩
    cases j with
    | zero => rw [first] at hc;linarith
    | succ j => exact ⟨j,by omega,by rwa [Nat.add_comm 1]⟩
  rintro ⟨j,hj,hc⟩
  exact ⟨1+j,by omega,hc⟩

private theorem next (Z : Stop) (n : ℕ) :
    (Z.part 1 0).share n + (Z.part 1 1).share n = 2*Z.share (n+1) := by
  have hh : row 2 = {0,1} := by ext x;rw [mem_row,mem_insert,mem_singleton];omega
  have ht := Z.split 1 n
  simp only [avg,hh,sum_insert (by decide : (0:ℤ) ∉ ({1}:Finset ℤ)),sum_singleton,
    pow_one,Nat.add_comm 1 n] at ht
  linarith

theorem maximal (Z : Stop) (hc : 0 ≤ C) : (Z.halo C).size ≤ C*Z.size := by
  apply ciSup_le
  intro n
  induction n generalizing Z with
  | zero =>
    by_cases h : 1 ≤ C*Z.size
    · exact (share_le _ _).trans h
    have he (r : ℤ) (_ : r ∈ row (2^0)) : ¬(Z.halo C).mark 0 r := by
      rintro ⟨i,hi,hi'⟩
      rw [show i=0 by omega,first] at hi'
      exact h hi'
    rw [share,frac_none he]
    exact mul_nonneg hc Z.size_nonneg
  | succ n ih =>
    by_cases h : 1 ≤ C*Z.size
    · exact (share_le _ _).trans h
    have hh := next (Z.halo C) n
    rw [open_part (lt_of_not_ge h),open_part (lt_of_not_ge h)] at hh
    have hu := Z.split_two 0 0
    rw [pow_zero,add_zero,part_zero] at hu
    linarith [ih (Z.part 1 0),ih (Z.part 1 1),congrArg (C*·) hu]

theorem soon (hs : Z.mark (k+i) x) (hi : i ≤ h) :
    (Z.halo (2^h)).mark k x := by
  classical
  let Y := Z.part k x
  have ha : Y.mark h 0 := by
    simp only [Y,part_mark,mul_zero,zero_add]
    exact Z.grow (by omega) hs
  have hb : 1 ≤ 2^h*Y.share h := by
    rw [share,frac_card,mul_div_cancel₀ _ (by positivity)]
    exact_mod_cast card_pos.mpr
      (show ((row (2^h)).filter (Y.mark h)).Nonempty from
        ⟨0,mem_filter.mpr ⟨mem_row.mpr ⟨le_rfl,by positivity⟩,ha⟩⟩)
  exact ⟨k,le_rfl,hb.trans (mul_le_mul_of_nonneg_left (Y.share_size h) (by positivity))⟩

end Stop

end Erdos195.Surf
