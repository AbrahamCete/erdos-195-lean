import Erdos195.TideSeries

/-!
# An adaptive lower bound for all short-step cutoffs at once

At octave `k` we may stop the loss tree `r` levels early. Each omitted
level doubles the terminal cost. A ceiling logarithm of the number of
omitted levels is added to the observed depth to retain chord reach.
-/

namespace Erdos195.Tide
open Finset

def depth (k r : ℕ) := k-18-r+Nat.clog 2 (r+1)+3

theorem depth_zero (k : ℕ) : depth k 0 = k-18+3 := by
  have hh : Nat.clog 2 1 = 0 := Nat.eq_zero_of_le_zero (Nat.clog_le_of_le_pow (by decide))
  simp [depth,hh]

theorem depth_le {k r : ℕ} (hk : 18 ≤ k) (hr : r ≤ k-18) : depth k r ≤ k-15 := by
  have : Nat.clog 2 (r+1) ≤ r := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  unfold depth
  omega

noncomputable def count (p : Ranking) (k n : ℕ) :=
  (octave p (2^k)).total n

theorem count_mono (p : Ranking) (k : ℕ) : Monotone (count p k) := by
  intro i j h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

noncomputable def bid (p : Ranking) (k r : ℕ) :=
  (1 + count p k (depth k r)) * 2^r

private theorem nonempty (k : ℕ) : (range (k-18+1)).Nonempty :=
  nonempty_range_iff.mpr (by omega)

noncomputable def score (p : Ranking) (k : ℕ) :=
  (range (k-18+1)).inf' (nonempty k) (bid p k) - 1

theorem best (p : Ranking) (k : ℕ) :
    ∃ r ≤ k-18, score p k + 1 = bid p k r := by
  obtain ⟨r,hr,he⟩ := exists_mem_eq_inf' (nonempty k) (bid p k)
  have := mem_range.mp hr
  have hp : 0 < bid p k r := by unfold bid; positivity
  exact ⟨r,by omega,by rw [score,he]; omega⟩

theorem below (p : Ranking) {k r : ℕ} (hr : r ≤ k-18) :
    score p k + 1 ≤ bid p k r := by
  have he := inf'_le (bid p k) (show r ∈ range (k-18+1) by rw [mem_range]; omega)
  have hp : 0 < bid p k r := by unfold bid; positivity
  unfold score
  omega

theorem full (p : Ranking) (k : ℕ) : score p k ≤ count p k (k-18+3) := by
  have h := below (k := k) p (Nat.zero_le _)
  rw [bid,depth_zero,pow_zero,mul_one] at h
  omega

variable {p : Ranking} {K : ℕ}

/-- Only the measured finite boards have to be four-free. -/
theorem adaptive (hp : Function.Injective p)
    (h4 : ∀ k ≥ K, (octave p (2^k)).Sealed) : Diverges (score p) := by
  apply Diverges.strip (A := 3) (B := 3)
  apply dyadicRule.divergent (k := K+18) hp (fun k hk => ⟨hp,h4 k (by omega)⟩)
  intro k hk
  obtain ⟨r,hr,he⟩ := best p k
  refine ⟨k-18-r,r,Nat.clog 2 (r+1),by omega,Nat.le_pow_clog (by decide) _,?_⟩
  let w := octave p (2^k)
  have hc : 1+charge w (k-18-r+Nat.clog 2 (r+1)) ≤ 3*(1+count p k (depth k r)) := by
    change 1 + (3*w.total (depth k r) - w.credit (depth k r)) ≤ 3*(1+w.total (depth k r))
    omega
  have hh := Nat.mul_le_mul_right (2^r) hc
  rw [mul_assoc 3,← bid,← he] at hh
  exact hh.trans (by omega)

theorem harmonic (hp : Function.Injective p)
    (h4 : ∀ k ≥ K, (octave p (2^k)).Sealed) :
    ¬ Summable fun k : ℕ => (count p k (k-18+3):ℝ)/2^k := by
  intro hs
  apply adaptive hp h4
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hs
  intro i
  exact div_le_div_of_nonneg_right (by exact_mod_cast full p i) (by positivity)

/-- The same arbitrarily late octave works for *every* cutoff. -/
theorem simultaneous (hp : Function.Injective p)
    (h4 : ∀ k ≥ K, (octave p (2^k)).Sealed)
    {g : ℕ → ℝ} (hg : Summable g) (A : ℕ) :
    ∃ k ≥ A+18, ∀ r ≤ k-18,
      1 + g k * 2^k < (1+(count p k (depth k r):ℝ))*2^r := by
  obtain ⟨k,hk,h⟩ := (adaptive hp h4).growth hg (A+18)
  refine ⟨k,hk,fun r hr => ?_⟩
  have he : (score p k:ℝ)+1 ≤ (1+(count p k (depth k r):ℝ))*2^r := by
    exact_mod_cast (show score p k + 1 ≤ (1 + count p k (depth k r))*2^r from below p hr)
  linarith

end Erdos195.Tide
