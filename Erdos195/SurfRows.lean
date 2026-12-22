import Erdos195.SwellPair

/-! # Averaging finite tests on the low bits

A cylinder test at depth `k` reads only a residue modulo `2^k`.
We use finite averages throughout, without choosing an infinite path.
-/

namespace Erdos195.Surf
open Erdos195.Span Finset

noncomputable section
open scoped Classical

def avg (k : ℕ) (f : ℤ → ℝ) : ℝ := (∑ x ∈ row (2^k), f x)/2^k

def flag (A : ℤ → Prop) (x : ℤ) : ℝ := if A x then 1 else 0
def frac (k : ℕ) (A : ℤ → Prop) : ℝ := avg k (flag A)

variable {k i j : ℕ} {a b d m r s x : ℤ} {A B : ℤ → Prop} {f g : ℤ → ℝ}

theorem mem_mod (x : ℤ) (k : ℕ) : x%2^k ∈ row (2^k) :=
  mem_row.mpr ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩

theorem row_cast (k : ℕ) : ((row (2^k)).card:ℝ) = 2^k := by
  exact_mod_cast (show ((row (2^k)).card:ℤ) = 2^k from wt_row (by positivity))

@[simp] theorem avg_const (k : ℕ) (z : ℝ) : avg k (fun _ => z) = z := by
  rw [avg,sum_const,nsmul_eq_mul,row_cast,mul_div_cancel_left₀ _ (by positivity)]

theorem avg_mono (h : ∀ x ∈ row (2^k), f x ≤ g x) : avg k f ≤ avg k g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem avg_add (k : ℕ) (f g : ℤ → ℝ) :
    avg k (fun x => f x + g x) = avg k f + avg k g := by
  unfold avg;rw [sum_add_distrib,add_div]

theorem avg_sub (k : ℕ) (f g : ℤ → ℝ) :
    avg k (fun x => f x - g x) = avg k f - avg k g := by
  unfold avg;rw [sum_sub_distrib,sub_div]

theorem avg_mul (k : ℕ) (c : ℝ) (f : ℤ → ℝ) :
    avg k (fun x => c * f x) = c * avg k f := by
  unfold avg;rw [←mul_sum,mul_div_assoc]

theorem avg_sum {ι : Type} (k : ℕ) (s : Finset ι) (f : ι → ℤ → ℝ) :
    avg k (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg k (f i) := by
  simp only [avg,div_eq_mul_inv,←sum_mul]
  rw [sum_comm]

theorem frac_card (k : ℕ) (A : ℤ → Prop) :
    frac k A = (((row (2^k)).filter A).card:ℝ)/2^k := by
  unfold frac avg flag; rw [sum_boole]

theorem frac_nonneg (k : ℕ) (A : ℤ → Prop) : 0 ≤ frac k A := by
  rw [frac_card];positivity

theorem frac_le (k : ℕ) (A : ℤ → Prop) : frac k A ≤ 1 := by
  rw [frac_card,div_le_iff₀ (by positivity),one_mul,←row_cast k]
  exact_mod_cast card_filter_le _ _

theorem frac_mono (h : ∀ x ∈ row (2^k), A x → B x) : frac k A ≤ frac k B := by
  apply avg_mono
  intro x hx
  unfold flag
  split_ifs with ha hb <;> norm_num
  exact hb (h _ hx ha)

theorem frac_union (k : ℕ) (A B : ℤ → Prop) :
    frac k (fun x => A x ∨ B x) ≤ frac k A + frac k B := by
  unfold frac;rw [←avg_add]
  exact avg_mono fun x _ => by simp only [flag];split_ifs <;> norm_num;tauto

theorem frac_all (h : ∀ x ∈ row (2^k), A x) : frac k A = 1 := by
  rw [frac_card,filter_true_of_mem h,row_cast,div_self (by positivity)]

theorem frac_none (h : ∀ x ∈ row (2^k), ¬A x) : frac k A = 0 := by
  rw [frac_card,filter_false_of_mem h];simp

end

end Erdos195.Surf
