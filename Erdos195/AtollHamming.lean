import Erdos195.AtollMatch

/-! # The next-bit interpretation and the exact disagreement count -/

namespace Erdos195.Atoll
open Reef

namespace Script

/-- The arithmetic definition in `digits` uses the ordinary binary
digit in the 2-adic expansion, including at negative integers. -/
theorem digits_iff (f : ℕ → ℤ → ℤ) (i : ℕ) (x : ℤ) :
    (digits f).ok i x ↔ (x/2^i)%2=f i (x%2^i)%2 := by
  let m := (2:ℤ)^i
  let b := f i (x%m)
  change 2^(i+1) ∣ x-(x%m+m*b) ↔ _
  rw [pow_succ]
  change m*2 ∣ x-(x%m+m*b) ↔ (x/m)%2=b%2
  rw [show x-(x%m+m*b)=m*(x/m)-m*b by have := Int.emod_add_mul_ediv x m;omega]
  exact (Int.modEq_iff_dvd.symm.trans
    (Int.ModEq.mul_left_cancel_iff' (by unfold m;positivity : m ≠ 0))).trans
      ⟨fun h => h.symm,fun h => h.symm⟩

/-- A causal predictor is evaluated at the actual earlier digits
of Y. For a fixed target sequence use a predictor ignoring its second
argument. -/
def mistakes (f : ℕ → ℤ → ℤ) (Y : ℕ → ℤ) (j : ℕ) :=
  ((Finset.range j).filter (fun i => (Y (i+1)/2^i)%2 ≠ f i (Y i%2^i)%2)).card

theorem hamming (f : ℕ → ℤ → ℤ) {Y : ℕ → ℤ} (h : Path Y) (j : ℕ) :
    (digits f).errors j (Y j) = mistakes f Y j := by
  classical
  induction j with
  | zero => simp [errors,mistakes]
  | succ j ih =>
    have he := Int.modEq_iff_dvd.mpr (h j (j+1) (by omega))
    change Y j%2^j=Y (j+1)%2^j at he
    rw [step,(digits f).same (h j (j+1) (by omega)),ih]
    by_cases hw : (Y (j+1)/2^j)%2=f j (Y j%2^j)%2
    · simp [mistakes,Finset.range_add_one,Finset.filter_insert,digits_iff,←he,hw]
    simp [mistakes,Finset.range_add_one,Finset.filter_insert,digits_iff,←he,hw]

end Script

theorem hamming (f : ℕ → ℤ → ℤ) {ρ : ℕ → ℕ} (hρ : Filter.Tendsto ρ Filter.atTop Filter.atTop)
    {p : Ranking} (hp : Function.Injective p) (h4 : FourFree p) :
    ∃ Y, Path Y ∧ Tracks p Y ∧
      (∀ M : ℕ, ∃ J, ∀ j ≥ J, M*Script.mistakes f Y j ≤ j) ∧
      ∀ M : ℕ, ∃ I, ∀ i ≥ I, ∀ j ≥ i,
        M*Script.mistakes f Y j+i ≤ M*(Script.mistakes f Y i+ρ j)+j := by
  obtain ⟨Y,h,hT⟩ := atoll (Script.digits f) hρ hp h4
  exact ⟨Y,h.path,hT,by simpa only [Script.hamming f h.path] using h.rare,
    by simpa only [Script.hamming f h.path] using h.localBound⟩

end Erdos195.Atoll
