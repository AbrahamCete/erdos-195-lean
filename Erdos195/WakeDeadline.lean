import Erdos195.WakeField

/-! # Independent deadlines between widely spaced spatial scales -/

namespace Erdos195.Wake
open Tide Finset

variable {p : Ranking} {a b k s j T : ℕ}

theorem finite_time (hp : Function.Injective p) (T a w : ℕ) :
    Outward.mass p T a w ≤ T := by
  rw [Outward.mass,← card_filter,← card_range T]
  apply card_le_card_of_injOn (fun i => p (↑(a+i)))
  · intro x hx
    exact mem_range.mpr (by simpa only [card_range] using (mem_filter.mp hx).2)
  · intro x _ y _ he
    have e : (↑(a+x):ℤ) = ↑(a+y) := hp he
    omega

theorem late (hp : Function.Injective p) (hb : T*2^j ≤ 2^b) :
    Outward.density p T (2^b) ≤ 1/(2:ℝ)^(j+1) := by
  have hh := Nat.mul_le_mul_right (2^j) (finite_time hp T (2*2^b) (2*2^b))
  have he := hh.trans hb
  unfold Outward.density
  rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ]
  push_cast
  have h : (Outward.mass p T (2*2^b) (2*2^b):ℝ)*2^j ≤ 2^b := by exact_mod_cast he
  linarith

theorem deadline (hp : Function.Injective p) (h : RayFree p)
    (hs : 0 < s) (ha : s+s+18 ≤ a) (hak : a ≤ k) (hkb : k ≤ b)
    (hb : b ≤ 2^s) (ht : T*2^j ≤ 2^b) :
    Outward.density p T (2^k) ≤ 1/(2:ℝ)^(j+1) +
      ∑ i ∈ Ico a b, price p s s i := by
  have e := (abs_le.mp (travel hp h hs (ha.trans hak) hkb hb T)).2
  have hl : ∑ i ∈ Ico k b, price p s s i ≤ ∑ i ∈ Ico a b, price p s s i := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => price_nonneg ..)
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨by omega,hu⟩
  linarith only [e,hl,late hp ht]

private theorem geometric (N : ℕ) :
    ∑ i ∈ range N, 1/(2:ℝ)^(i+1) ≤ 1 := by
  have eq : ∑ i ∈ range N, 1/(2:ℝ)^(i+1) + 1/2^N = 1 := by
    induction N with
    | zero => norm_num
    | succ N ih => rw [sum_range_succ,pow_succ,← div_div]; linarith
  linarith [show (0:ℝ) < 1/2^N by positivity]

variable {v : ℕ → ℕ} {d N : ℕ}

/-- An elementary overlap bound: each intervening price can be used
at most `d` times. The widths of the individual intervals do not matter. -/
theorem lanes (p : Ranking) (hv : Monotone v)
    (ha : s+s+18 ≤ v 0) (hb : v (N+d) ≤ 2^s) :
    ∑ j ∈ range N, ∑ k ∈ Ico (v j) (v (j+d)), price p s s k ≤ d*energy p s := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₀ : v (N+d) ≤ 2^s := (hv (by omega)).trans hb
    have h₁ := path p hv d N s
    rw [add_comm d N] at h₁
    simp only [add_comm d] at h₁
    have h₂ := part p (ha.trans (hv (Nat.zero_le d))) h₀
    have he (j : ℕ) : ∑ k ∈ Ico (v j) (v (j+(d+1))), price p s s k =
        ∑ k ∈ Ico (v j) (v (j+d)), price p s s k +
          ∑ k ∈ Ico (v (j+d)) (v (j+d+1)), price p s s k := by
      rw [← Nat.add_assoc]
      exact (sum_Ico_consecutive _ (hv (by omega)) (hv (by omega))).symm
    simp_rw [he]
    rw [sum_add_distrib,h₁,Nat.cast_succ]
    linarith only [ih h₀,h₂]

/-- At each index choose both the physical octave and the time budget.
The aggregate early fraction is bounded independently of their number. -/
theorem deadlines (hp : Function.Injective p) (h : RayFree p)
    (hs : 0 < s) (hv : Monotone v)
    (ha : s+s+18 ≤ v 0) (hb : v (N+d) ≤ 2^s)
    (k T : ℕ → ℕ)
    (hw : ∀ i < N, v i ≤ k i ∧ k i ≤ v (i+d) ∧ T i * 2^i ≤ 2^(v (i+d))) :
    ∑ i ∈ range N, Outward.density p (T i) (2^(k i)) ≤
      1 + d*energy p s := by
  apply le_trans _ (add_le_add (geometric N) (lanes p hv ha hb))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨hl,hu,ht⟩ := hw i (mem_range.mp hi)
  have := mem_range.mp hi
  exact deadline hp h hs (ha.trans (hv (Nat.zero_le i))) hl hu ((hv (by omega)).trans hb) ht

end Erdos195.Wake
