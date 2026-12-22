import Erdos195.BillowVolume

/-!
# A fourth-root divergence law for all outward triples

For each octave erase any set of sites, and count the surviving
outward triples by their start and step. The square-root price of
the erasures plus the fourth-root price of the survivors diverges.
-/

namespace Erdos195.Billow

open Finset Real

variable {w : ℕ → ℕ} {X z L H B : ℕ} {E : Finset ℕ}

/-- Distinct increasing-time progressions in [X,10X] avoiding E. -/
def triples (w : ℕ → ℕ) (X : ℕ) (E : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((Icc X (10*X)) ×ˢ Icc 1 (10*X)).filter fun e =>
    e.1+2*e.2 ≤ 10*X ∧ w e.1 < w (e.1+e.2) ∧ w (e.1+e.2) < w (e.1+2*e.2) ∧
    Disjoint (target e) E

theorem included : shots w X z L H E ⊆ triples w X E := by
  classical
  intro e he
  obtain ⟨m,_,s,d⟩ := mem_filter.mp he
  have right := s.2.2.2 (e.1+2*e.2) (by simp [marked])
  exact mem_filter.mpr ⟨m,right.2.1,s.2.1,s.2.2.1,d⟩

theorem Center.quadratic (c : Center w X z B) (hs : 2^46 * B ≤ X)
    (he : 2^92 * B^2 * E.card ≤ X) :
    X^2 < 2^183 * B^4 * (triples w X E).card := by
  obtain ⟨L,H,_,_,_,many⟩ := c.volume le_rfl (by change 2^46 * B ≤ X; exact hs) E
    (by change 2^92 * B^2 * E.card ≤ X; exact he)
  exact lt_of_lt_of_le many (Nat.mul_le_mul_left _ (card_le_card included))

noncomputable def toll (w : ℕ → ℕ) (E : ℕ → Finset ℕ) (k : ℕ) : ℝ :=
  √((E k).card / (2:ℝ)^k) + √(√((triples w (2^k) (E k)).card / ((2:ℝ)^k)^2))

private theorem fourth {x y b : ℝ} (hx : 0 < x) (hb : 0 < b) (hy : 0 ≤ y)
    (h : x^2 < 2^183 * b^4 * y) : 1/b ≤ 2^46 * √(√(y/x^2)) := by
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  have f : (√(√(y/x^2)))^4 = y/x^2 := by
    rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  rw [one_div_pow,mul_pow,f,mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h,show 0 ≤ b^4*y by positivity]

theorem balance (w : ℕ → ℕ) (E : ℕ → Finset ℕ) (k : ℕ) :
    flux w k ≤ 2^46 * ((1/2)^k + toll w E k) := by
  obtain ⟨z,c⟩ := center w k
  unfold flux toll
  let b := index w k
  by_cases hs : 2^46 * 2^b ≤ 2^k
  · by_cases he : 2^92 * (2^b)^2 * (E k).card ≤ 2^k
    · have h : ((2:ℝ)^k)^2 < 2^183 * ((2:ℝ)^b)^4 * (triples w (2^k) (E k)).card :=
        by exact_mod_cast c.quadratic hs he
      apply le_trans (fourth (by positivity) (by positivity) (by positivity) h)
      gcongr
      exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_left (by positivity))
    · have h : (2:ℝ)^k < 2^92 * ((2:ℝ)^b)^2 * (E k).card :=
        by exact_mod_cast lt_of_not_ge he
      have g : 1/(2:ℝ)^b ≤ 2^46 * √((E k).card / (2:ℝ)^k) := by
        apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
        rw [one_div_pow,mul_pow,sq_sqrt (by positivity),mul_div_assoc',
          div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [h]
      apply le_trans g
      gcongr
      exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_right (by positivity))
  · have h : (2:ℝ)^k < 2^46 * (2:ℝ)^b := by exact_mod_cast lt_of_not_ge hs
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (show (0:ℝ) ≤ 2^46 by positivity))
    rw [one_div_pow,mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
    exact le_of_lt (by simpa [b] using h)

/-- Erasures and survivors cannot both have summable prices. -/
theorem fourth_root (hw : Function.Injective w) (h : AgainstRay w) (E : ℕ → Finset ℕ) :
    ¬ Summable (toll w E) := by
  intro s
  apply divergent hw h
  exact Summable.of_nonneg_of_le (fun k => (flux_pos w k).le)
    (balance w E) ((summable_geometric_two.add s).mul_left _)

end Erdos195.Billow
