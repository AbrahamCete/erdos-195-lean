import Erdos195.HarbourAngle

/-! # Charging the lower-bound induction only once per refinement -/

namespace Erdos195.Harbour

open Sieve Ray
open scoped Classical

variable {D : Set ℕ} {e : Preference} {x y : ℤ} {i j : ℕ} {v : ℝ}

theorem floor_mono (D : Set ℕ) (e : Preference) (x : ℤ) :
    Monotone fun t => upper D e x t - fee D t := by
  apply monotone_nat_of_le_succ
  intro t
  unfold upper fee
  simp only [← sub_div,add_sub_cancel_right]
  rw [label,mask_step]
  split
  · rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    split <;> push_cast <;> nlinarith [show 0 < (2:ℝ)^(mask D t).card by positivity]
  · exact le_rfl

theorem refine_cost (D : Set ℕ) (e : Preference) (x : ℤ) (h : i ≤ j) :
    upper D e x i ≤ upper D e x j + fee D i := by
  linarith [floor_mono D e x h,fee_pos D j]

theorem spare (h : upper D e x i + fee D i ≤ 1) :
    label D e x i + 1 < 2^(mask D i).card := by
  unfold upper fee at h
  rw [← add_div,div_le_one (by positivity)] at h
  exact_mod_cast h

theorem up_one (h : label D e y i = label D e x i + 1) :
    upper D e y i = upper D e x i + fee D i := by
  unfold upper fee
  rw [h,← add_div]
  push_cast
  ring

/-- All words whose upper endpoint is below the available credit,
through the given radius. -/
def Pool (D : Set ℕ) (e : Preference) (F : Set ℤ) (l : ℕ) (R : ℤ) (v : ℝ) :=
  ∀ x : ℤ, 0 ≤ x → x ≤ R → upper D e x l ≤ v → x ∈ F

variable {F : Set ℤ} {R : ℤ}

theorem Pool.refine (h : Pool D e F i R v) (hh : i ≤ j) :
    Pool D e F j R (v - fee D i) :=
  fun x hx hu hp => h _ hx hu (by linarith [refine_cost D e x hh])

/-- Removing h digits multiplies a fee by at most 2^h, even when
the active mask has arbitrarily long gaps. -/
theorem trim_le (D : Set ℕ) (t h : ℕ) : fee D (t-h) ≤ 2^h * fee D t := by
  have hh : (mask D t).card ≤ h + (mask D (t-h)).card := by
    induction h with
    | zero => simp
    | succ h ih =>
      have hl : (mask D (t-h)).card ≤ (mask D (t-(h+1))).card + 1 := by
        have h₀ := Finset.card_le_card (mask_mono D
          (show t-h ≤ t-(h+1)+1 by omega))
        rw [mask_step] at h₀
        split at h₀ <;> omega
      omega
  unfold fee
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hh

theorem trim_summable {u : ℕ → ℕ} (h : Summable fun t => fee D (u t)) (j : ℕ) :
    Summable fun t => fee D (u t-j) :=
  (h.mul_left ((2:ℝ)^j)).of_nonneg_of_le (fun _ => (fee_pos _ _).le) fun _ => trim_le _ _ _

end Erdos195.Harbour
