import Erdos195.BranchQuiet

/-! # Every summable logarithmic tariff, without a monotonicity assumption -/

namespace Erdos195.Branch
open Surge Finset Tide

def cumulative (a : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range (j+1), a i

theorem cumulative_mono (a : ℕ → ℕ) : Monotone (cumulative a) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    (fun _ _ _ => Nat.zero_le _)

theorem cheap_cumulative {a : ℕ → ℕ} (ha : Cheap a) : Cheap (cumulative a) := by
  let f (i : ℕ) := (a i : ℝ)/2^i
  let g (i : ℕ) := (cumulative a i : ℝ)/2^i
  have he (n : ℕ) : (∑ i ∈ range n, g i) + 2*((∑ i ∈ range n, a i : ℕ) : ℝ)/2^n =
      2 * ∑ i ∈ range n, f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ,sum_range_succ,mul_add,←ih]
      unfold g f cumulative
      rw [sum_range_succ,pow_succ]
      simp only [Nat.cast_add]
      ring
  change Summable g
  apply summable_of_sum_range_le (c := 2*∑' i, f i) (fun _ => by unfold g;positivity)
  intro n
  apply le_trans _ (mul_le_mul_of_nonneg_left ((show Summable f from ha).sum_le_tsum
    (range n) (fun _ _ => by unfold f;positivity)) (by norm_num : (0:ℝ) ≤ 2))
  rw [←he]
  exact le_add_of_nonneg_right (by positivity)

theorem cheap_shift {a : ℕ → ℕ} (ha : Cheap a) (J : ℕ) : Cheap (fun i => a (i+J)) := by
  have t := ((summable_nat_add_iff J).mpr (show
    Summable (fun j => (a j : ℝ)/2^j) from ha)).mul_left (2^J : ℝ)
  apply t.congr
  intro i
  rw [pow_add]
  field_simp

theorem cheap_add {a b : ℕ → ℕ} (ha : Cheap a) (hb : Cheap b) :
    Cheap (fun j => a j + b j) := by
  unfold Cheap at *
  apply (ha.add hb).congr
  intro j
  rw [Nat.cast_add,add_div]

variable {p : Ranking} {a : ℕ → ℕ}

theorem raw (hp : Function.Injective p) (h4 : FourFree p) (ha : Cheap a)
    (X : ℤ) (hx : 1 ≤ X) :
    ∃ (j : ℕ) (x t : ℤ), X*2^j ≤ |x| ∧ X*2^(a j) ≤ |x| ∧
      0 < x*t ∧ 2^j ∣ t ∧ t*t ≤ 10^21*2^j*|x| ∧ Desc p x t := by
  let M : Budget := ⟨max (10^26) (2*X),cumulative a,cumulative_mono _,cheap_cumulative ha⟩
  have h := impossible hp h4 (show 10^26 ≤ M.scale from le_max_left _ _)
  unfold Deny at h
  push Not at h
  obtain ⟨j,x,t,ht,hp',hd,hc,he⟩ := h
  have hg : a j ≤ M.rate j := single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
    (show j ∈ range (j+1) from mem_range.mpr (by omega))
  have hi := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hg
  have hm : 2*X ≤ M.scale := le_max_right _ _
  have hw := mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ (2:ℤ)^j+2^(M.rate j))
  unfold fee at ht
  exact ⟨j,x,t,by linarith [show 0 < X*2^(M.rate j) by positivity],
    by linarith [mul_le_mul_of_nonneg_left hi (by omega : 0 ≤ X),show 0 < X*2^j by positivity],hp',hd,hc,he⟩

end Erdos195.Branch
