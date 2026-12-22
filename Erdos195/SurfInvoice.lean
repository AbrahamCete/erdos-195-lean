import Erdos195.SurfValve

/-! # Charging the logarithmic service on a finite tree

Through generation `n`, the total bill including all inherited tags
is at most a quadratic in `n` times the proportion already stopped.
-/

namespace Erdos195.Surf
open Erdos195.Span Shoal Finset

noncomputable section
open scoped Classical

def ledger (Z : Stop) (n : ℕ) : Tags :=
  fun i => if i ≤ n then (row (2^i)).filter (Z.mark i) else ∅

variable {Z : Stop} {Γ : ℕ → ℕ} {R n k i : ℕ} {s : Finset ℕ}
    {p : Ranking} {x : ℤ}

private theorem selected (hj : ∀ i ∈ s, k ≤ i) :
    ∑ i ∈ s, ((i:ℝ)+1)/2^i ≤ 4*((k:ℝ)+1)/2^k := by
  let a (i : ℕ) : ℝ := -(2*((i:ℝ)+2)/2^i)
  let N := k+s.sup id+1
  have hs : s ⊆ Ico k N := fun i hi => mem_Ico.mpr
    ⟨hj i hi,by have := le_sup (f := id) hi;unfold N;simp only [id_eq] at this;omega⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  have hh (i : ℕ) : ((i:ℝ)+1)/2^i = a (i+1)-a i := by
    unfold a;rw [pow_succ];push_cast;ring
  simp_rw [hh]
  rw [sum_Ico_sub a (by unfold N;omega)]
  have he : a N ≤ 0 := neg_nonpos.mpr (by positivity)
  have ht : -a k ≤ 4*((k:ℝ)+1)/2^k := by
    unfold a;rw [neg_neg];apply div_le_div_of_nonneg_right _ (by positivity);linarith
  linarith

private theorem units (Z : Stop) (n i : ℕ) :
    (volume (ledger Z n) i : ℝ) =
    ∑ j ∈ range (n+1), if j ≤ i then (((row (2^j)).filter (Z.mark j)).card:ℝ) else 0 := by
  unfold volume ledger;rw [Nat.cast_sum]
  let f (j : ℕ) := (((row (2^j)).filter (Z.mark j)).card:ℝ)
  rw [show (fun j => (((if j ≤ n then (row (2^j)).filter (Z.mark j) else ∅).card):ℝ)) =
    (fun j => if j ≤ n then f j else 0) by funext j;split <;> simp [f]]
  rw [←sum_filter,←sum_filter]
  exact sum_congr (by ext j;simp only [mem_filter,mem_range];omega) (fun _ _ => rfl)

private theorem tier (Z : Stop) (s : Finset ℕ) (hk : k ≤ n) :
    (∑ i ∈ s, ((i:ℝ)+1)/2^i *
      (if k ≤ i then (((row (2^k)).filter (Z.mark k)).card:ℝ) else 0)) ≤
      4*((n:ℝ)+1)*Z.share n := by
  let f := (((row (2^k)).filter (Z.mark k)).card:ℝ)
  simp only [mul_ite,mul_zero,←sum_filter,←sum_mul]
  have hs := selected (s := s.filter (k ≤ ·)) (k := k) (fun _ hi => (mem_filter.mp hi).2)
  apply le_trans (mul_le_mul_of_nonneg_right hs (by positivity))
  have he : Z.share k = f/2^k := frac_card _ _
  rw [div_mul_eq_mul_div, mul_div_assoc, ← he]
  exact mul_le_mul (by gcongr) (Z.mono hk) (Z.share_pos k) (by positivity)

theorem tab (Z : Stop) (hΓ : ∀ i, Γ i ≤ R*(i+1)) (n : ℕ) (s : Finset ℕ) :
    ∑ i ∈ s, loadAt Γ (ledger Z n) i ≤ 4*R*((n:ℝ)+1)^2*Z.share n := by
  let f (j i : ℕ) := ((i:ℝ)+1)/2^i *
    (if j ≤ i then (((row (2^j)).filter (Z.mark j)).card:ℝ) else 0)
  have hi (i : ℕ) : loadAt Γ (ledger Z n) i ≤ (R:ℝ)*∑ j ∈ range (n+1), f j i := by
    unfold loadAt f
    rw [←mul_sum,←units]
    have hh : (Γ i:ℝ) ≤ R*((i:ℝ)+1) := by exact_mod_cast hΓ i
    rw [←mul_assoc,←mul_div_assoc,div_mul_eq_mul_div]
    gcongr
  apply le_trans (sum_le_sum fun i _ => hi i)
  rw [←mul_sum,sum_comm]
  have ht := sum_le_card_nsmul (range (n+1)) (fun j => ∑ i ∈ s, f j i)
    (4*((n:ℝ)+1)*Z.share n) (fun j hj => tier Z s (Nat.le_of_lt_succ (mem_range.mp hj)))
  apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [card_range,nsmul_eq_mul];push_cast;exact le_of_eq (by ring)

end

end Erdos195.Surf
