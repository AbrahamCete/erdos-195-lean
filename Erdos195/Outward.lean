import Erdos195.OutwardSeries
import Erdos195.Radial
import Mathlib.Analysis.PSeries

/-!
# An inverse-square law for outward triples

The estimate on positive coordinates only assumes that the reverse
direction has no ordered four. No assumption on holes between ranks
or any quantitative growth of ranks is required.
-/

namespace Erdos195

namespace Outward

variable {p : Ranking} {B : ℕ → ℝ}

theorem against (h : FourFree p) : Against p := by
  intro a t _ _ h₁ h₂ h₃
  have hh := h (a+3*t) (a+2*t) h₁
  rw [show 2*(a+2*t)-(a+3*t) = a+t by omega,
      show 3*(a+2*t)-2*(a+3*t) = a by omega] at hh
  exact hh h₂ h₃

private theorem discretize (hB : ∀ i, 0 < B i) (hs : Summable (fun i => 1/B i)) :
    ∃ W : ℕ → ℕ, (∀ i, 0 < W i ∧ W i ≤ 2^i) ∧
      Summable (fun i : ℕ => (2:ℝ)^i / (W i : ℝ)^2) ∧
      ∀ i t : ℕ, t < W i → (t : ℝ)^2 ≤ 2^i * B i := by
  classical
  have big (i : ℕ) : ∃ n : ℕ, 2^i * B i < (n : ℝ)^2 := by
    obtain ⟨n,hn⟩ := exists_nat_gt (2^i * B i + 1)
    have h₀ := hB i
    have hu : 1 ≤ (n:ℝ) := le_trans (le_add_of_nonneg_left (by positivity)) hn.le
    exact ⟨n,(lt_of_lt_of_le (lt_add_one _) hn.le).trans_le (le_self_pow₀ hu (by decide))⟩
  let w (i : ℕ) := Nat.find (big i)
  have he (i : ℕ) : 2^i * B i < (w i : ℝ)^2 := Nat.find_spec (big i)
  refine ⟨fun i => min (2^i) (w i),fun i => ⟨?_,min_le_left _ _⟩,?_,?_⟩
  · have hh : 0 < w i := by
      by_contra! h
      have ha := he i
      rw [show w i = 0 by omega,Nat.cast_zero,zero_pow (by decide)] at ha
      have := hB i
      exact (not_lt_of_ge (by positivity)) ha
    exact lt_min (by positivity) hh
  · have h₀ : Summable (fun i : ℕ => 1 / (2:ℝ)^i) := by
      simpa only [one_div,inv_pow] using summable_geometric_two
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (h₀.add hs)
    intro i
    have hb := hB i
    dsimp only
    rcases le_total (2^i) (w i) with h | h
    · rw [min_eq_left h,Nat.cast_pow,Nat.cast_ofNat]
      calc
        _ = 1 / (2:ℝ)^i := by field_simp
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h]
      apply le_trans _ (le_add_of_nonneg_left (by positivity))
      have ht := he i
      have hx : 0 < (w i : ℝ)^2 := (by positivity : 0 < 2^i * B i).trans ht
      rw [div_le_div_iff₀ hx hb,one_mul]
      exact ht.le
  · intro i t ht
    exact not_lt.mp (Nat.find_min (big i) ((lt_min_iff.mp ht).2))

/-- The factor B may oscillate arbitrarily; no regularity or
monotonicity is required. The width is the entire span 2t. -/
theorem weighted (hp : Function.Injective p) (h : Against p)
    (hB : ∀ i, 0 < B i) (hs : Summable (fun i => 1/B i)) (A n : ℕ) :
    ∃ k : ℕ, A ≤ k ∧ ∃ x t : ℕ, 2^k ≤ x ∧ 0 < t ∧ x+2*t ≤ 10*2^k ∧
      (2*(t:ℝ))^2 ≤ 2^k * B k ∧ n ≤ p x ∧ p x < p (↑(x+t)) ∧
      p (↑(x+t)) < p (↑(x+2*t)) := by
  obtain ⟨W,hw,ht,hg⟩ := discretize hB hs
  obtain ⟨k,hk,x,t,hx,h₀,hu,hl,h₁,h₂,h₃⟩ := gauge hp h hw ht A n
  have he := hg k (2*t.toNat) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  refine ⟨k,hk,x.toNat,t.toNat,?_,by omega,?_,he,?_⟩
  · have hu' : ((2^k:ℕ):ℤ) ≤ x := by exact_mod_cast hx
    omega
  · have hu' : x+2*t ≤ ((10*2^k:ℕ):ℤ) := by exact_mod_cast hu
    omega
  · rw [show (x.toNat:ℤ) = x by omega,show (↑(x.toNat+t.toNat):ℤ) = x+t by omega,
        show (↑(x.toNat+2*t.toNat):ℤ) = x+2*t by omega]
    exact ⟨h₁,h₂,h₃⟩

theorem log_cost : Summable (fun i : ℕ => 1 / ((i:ℝ)+1)^2) := by
  simpa only [Nat.cast_add,Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

end Outward

/-- Both directions and every affine sublattice, with an arbitrary
summable reciprocal budget. -/
theorem outward_lattice {p : Ranking} (hp : Function.Injective p) (h : FourFree p)
    (r : ℤ) {d : ℤ} (hd : d ≠ 0) {B : ℕ → ℝ}
    (hB : ∀ i, 0 < B i) (hs : Summable (fun i => 1/B i)) (A n : ℕ) :
    ∃ k : ℕ, A ≤ k ∧ ∃ x t : ℕ, 2^k ≤ x ∧ 0 < t ∧ x+2*t ≤ 10*2^k ∧
      (2*(t:ℝ))^2 ≤ 2^k * B k ∧ n ≤ p (r+d*x) ∧
      p (r+d*x) < p (r+d*↑(x+t)) ∧ p (r+d*↑(x+t)) < p (r+d*↑(x+2*t)) :=
  Outward.weighted (affine_inj hp r hd) (Outward.against (affine_fourFree h r d)) hB hs A n

/-- Explicit width bound on every ray: at most (k+1) times the
square root of 2^k, on arbitrarily late octaves. -/
theorem outward_ray {p : Ranking} (hp : Function.Injective p) (h : FourFree p)
    (r : ℤ) {d : ℤ} (hd : d ≠ 0) (A n : ℕ) :
    ∃ k : ℕ, A ≤ k ∧ ∃ x t : ℕ, 2^k ≤ x ∧ 0 < t ∧ x+2*t ≤ 10*2^k ∧
      (2*t)^2 ≤ 2^k * (k+1)^2 ∧ n ≤ p (r+d*x) ∧
      p (r+d*x) < p (r+d*↑(x+t)) ∧ p (r+d*↑(x+t)) < p (r+d*↑(x+2*t)) := by
  obtain ⟨k,hk,x,t,hx,ht,hu,hw,hn,h₁,h₂⟩ := outward_lattice hp h r hd
    (B := fun i => ((i:ℝ)+1)^2) (fun _ => by positivity) Outward.log_cost A n
  exact ⟨k,hk,x,t,hx,ht,hu,by exact_mod_cast hw,hn,h₁,h₂⟩

end Erdos195
