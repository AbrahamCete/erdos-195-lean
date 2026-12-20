import Erdos195.SieveCriterion
import Mathlib.Analysis.PSeries

/-!
# The level test in ordered coordinates

For strictly increasing levels d(n), the charge through d(n) is exactly
d(n) / 2^n plus half the partial sum of d(j) / 2^j up to n−1.
In particular, logarithmic losses relative to a bare geometric
sequence of levels are affordable.
-/

namespace Erdos195.Sieve

open Finset

variable {d : ℕ → ℕ}

theorem count_levels (hd : StrictMono d) {m n : ℕ}
    (h : ∀ i, d i < m ↔ i < n) :
    (mask (Set.range d) m).card = n := by
  have he : mask (Set.range d) m = (range n).image d := by
    ext x
    rw [mem_mask,mem_image]
    constructor
    · rintro ⟨hl,⟨j,rfl⟩⟩
      exact ⟨j,mem_range.mpr ((h j).mp hl),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(h j).mpr (mem_range.mp hj),⟨j,rfl⟩⟩
  rw [he,card_image_of_injective _ hd.injective,card_range]

noncomputable def term (d : ℕ → ℕ) (n : ℕ) : ℝ := d n / (2:ℝ)^n

theorem paid_levels (hd : StrictMono d) (n : ℕ) :
    paid (Set.range d) (d n) = term d n + (∑ j ∈ range n, term d j)/2 := by
  induction n with
  | zero =>
    have hh : ∀ j ∈ range (d 0), fee (Set.range d) (j+1) = 1 := by
      intro j hj
      have hl := mem_range.mp hj
      have he : (mask (Set.range d) (j+1)).card = 0 := by
        apply count_levels hd
        intro i
        have := hd.monotone (Nat.zero_le i)
        omega
      simp [fee,he]
    unfold paid
    rw [sum_congr rfl hh]
    simp [term]
  | succ n ih =>
    have h := hd (Nat.lt_succ_self n)
    have hh : ∀ j ∈ Ico (d n) (d (n+1)), fee (Set.range d) (j+1) = 1 / 2^(n+1) := by
      intro j hj
      obtain ⟨hl,hu⟩ := mem_Ico.mp hj
      have he : (mask (Set.range d) (j+1)).card = n+1 := by
        apply count_levels hd
        intro i
        constructor
        · intro ht
          exact hd.lt_iff_lt.mp (by omega)
        · intro ht
          have := hd.monotone (Nat.le_of_lt_succ ht)
          omega
      rw [fee,he]
    unfold paid at *
    rw [← sum_range_add_sum_Ico _ h.le,ih,sum_congr rfl hh,sum_const,nsmul_eq_mul,
      Nat.card_Ico,Nat.cast_sub h.le,sum_range_succ]
    unfold term
    rw [pow_succ]
    ring

theorem levels_iff (hd : StrictMono d) :
    Diverges (Set.range d) ↔ ¬Summable (term d) := by
  let q := term d
  let D := Set.range d
  have nn (n : ℕ) : 0 ≤ q n := by unfold q term; positivity
  constructor
  · intro hn h
    apply hn
    apply (summable_nat_add_iff (f := fee D) 1).mp
    apply summable_of_sum_range_le (c := (∑' j, q j) + (∑' j, q j) / 2)
      (fun _ => (fee_pos _ _).le)
    intro n
    apply (paid_mono D (hd.id_le n)).trans
    rw [show D = Set.range d by rfl,paid_levels hd]
    have h₁ : q n ≤ ∑' j, q j := by
      simpa only [sum_singleton] using h.sum_le_tsum {n} (fun i _ => nn i)
    exact add_le_add h₁ (div_le_div_of_nonneg_right
      (h.sum_le_tsum _ (fun i _ => nn i)) (by norm_num))
  · intro hn h
    apply hn
    have hs := (summable_nat_add_iff 1).mpr h
    apply summable_of_sum_range_le (c := 2 * ∑' i, fee D (i+1)) nn
    intro n
    have hl : paid (Set.range d) (d n) ≤ ∑' i, fee D (i+1) :=
      hs.sum_le_tsum _ (fun _ _ => (fee_pos _ _).le)
    rw [paid_levels hd] at hl
    have : 0 ≤ term d n := nn n
    linarith

theorem powers : Diverges (Set.range (fun n : ℕ => 2^n : ℕ → ℕ)) := by
  have h : StrictMono (fun n : ℕ => 2^n : ℕ → ℕ) :=
    fun _ _ ht => Nat.pow_lt_pow_right (by decide) ht
  rw [levels_iff h]
  intro hs
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine hs.of_nonneg_of_le (fun _ => by positivity) ?_
  intro n
  unfold term
  push_cast
  rw [div_self (by positivity)]
  exact div_le_one_of_le₀ (by simp) (by positivity)

/-- A concrete near-geometric level set with a harmonic loss. -/
def harmonicLevels (n : ℕ) := n+1 + 2^n/(n+1)

theorem harmonic_inc : StrictMono harmonicLevels := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h : 2^n/(n+1) ≤ 2^(n+1)/(n+2) := by
    rw [Nat.le_div_iff_mul_le (by omega),pow_succ]
    calc
      _ ≤ 2^n/(n+1) * ((n+1)*2) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  exact Nat.add_lt_add_of_lt_of_le (Nat.lt_succ_self (n+1)) h

theorem harmonic : Diverges (Set.range harmonicLevels) := by
  rw [levels_iff harmonic_inc]
  intro hs
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine hs.of_nonneg_of_le (fun _ => by positivity) ?_
  intro n
  unfold term
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h : 2^n ≤ harmonicLevels n * (n+1) := by
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ (2^n) (show 0 < n+1 by omega)).le.trans
      (Nat.mul_le_mul_left _ (by unfold harmonicLevels; omega))
  exact_mod_cast h

end Erdos195.Sieve
