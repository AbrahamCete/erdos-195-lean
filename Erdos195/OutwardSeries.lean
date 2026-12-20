import Erdos195.OutwardDensity

/-! # A divergent series of prices for empty outward windows -/

namespace Erdos195.Outward

open Finset Filter

variable {p : Ranking} {W : ℕ → ℕ} {k : ℕ}

def Price (p : Ranking) (k : ℕ) (f : ℕ → ℝ) :=
  ∀ i ≥ k, ∀ T, density p T (2^i) ≤ density p T (2*2^i) + f i

namespace Price

variable {f : ℕ → ℝ}

/-- The finite estimate is uniform in the threshold T. -/
theorem telescoping (ht : Price p k f) (T m : ℕ) :
    density p T (2^k) ≤ density p T (2^(m+k)) +
      ∑ i ∈ range m, f (i+k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₀ := ht (m+k) (by omega) T
    rw [sum_range_succ,show m+1+k = m+k+1 by omega,pow_succ',← add_assoc,
      add_right_comm]
    exact ih.trans (add_le_add_left h₀ _)

/-- A completely old block followed by a completely new block
forces an intervening sum of at least one. -/
theorem finite (ht : Price p k f)
    (T m : ℕ) (ho : ∀ i < 2*2^k, p (↑(2*2^k+i : ℕ)) < T)
    (hn : ∀ i < 2*2^(m+k), T ≤ p (↑(2*2^(m+k)+i : ℕ))) :
    1 ≤ ∑ i ∈ range m, f (i+k) := by
  have a : density p T (2^k) = 1 := by
    have e : mass p T (2*2^k) (2*2^k) = 2*2^k := by
      unfold mass
      apply Eq.trans (b := ∑ _i ∈ range (2*2^k), (1:ℕ))
      · exact sum_congr rfl fun i hi => ite_eq_left (ho i (mem_range.mp hi))
      · simp
    rw [density,e,Nat.cast_mul,Nat.cast_ofNat,div_self (by positivity)]
  have b : density p T (2^(m+k)) = 0 := by
    have e : mass p T (2*2^(m+k)) (2*2^(m+k)) = 0 :=
      sum_eq_zero fun i hi => ite_eq_right (not_lt.mpr (hn i (mem_range.mp hi)))
    simp only [density,e,Nat.cast_zero,zero_div]
  simpa only [a,b,zero_add] using telescoping ht T m

theorem accumulate (hp : Function.Injective p) (ht : Price p k f) :
    ∃ m : ℕ, 1 ≤ ∑ i ∈ range m, f (i+k) := by
  let T := (range (2*2^k)).sup (fun i => p (↑(2*2^k+i : ℕ))) + 1
  obtain ⟨B,hB⟩ := radius hp T
  refine ⟨B,finite ht T B ?_ ?_⟩
  · intro i hi
    exact Nat.lt_succ_of_le (le_sup (f := fun i => p (↑(2*2^k+i : ℕ))) (mem_range.mpr hi))
  · intro i _
    have := Nat.lt_two_pow_self (n := B+k)
    exact hB _ (by omega)

theorem divergent (hp : Function.Injective p) (hf : ∀ i, 0 ≤ f i)
    (ht : Price p k f) : ¬ Summable f := by
  intro he
  obtain ⟨b,hb⟩ := eventually_atTop.1
    ((tendsto_sum_nat_add f).eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨m,hm⟩ := accumulate (f := f) (k := b+k) hp (fun i hi => ht i (by omega))
  have hl := ((summable_nat_add_iff (b+k)).mpr he).sum_le_tsum (range m)
    (fun _ _ => hf _)
  exact (not_le_of_gt (hb (b+k) (by omega))) (hm.trans hl)

end Price

theorem price (hp : Function.Injective p) (h : Against p)
    (ht : ∀ i ≥ k, 0 < W i ∧ W i ≤ 2^i ∧ Gap p (2^i) (W i)) :
    Price p k (fun i => fee (2^i) (W i)) := by
  intro i hi T
  obtain ⟨hl,hu,hg⟩ := ht i hi
  exact toll hp h hg rfl hu hl T

/-- A completely old block followed by a completely new block
forces an intervening sum of at least one. -/
theorem finite (hp : Function.Injective p) (h : Against p)
    (ht : ∀ i ≥ k, 0 < W i ∧ W i ≤ 2^i ∧ Gap p (2^i) (W i))
    (T m : ℕ) (ho : ∀ i < 2*2^k, p (↑(2*2^k+i : ℕ)) < T)
    (hn : ∀ i < 2*2^(m+k), T ≤ p (↑(2*2^(m+k)+i : ℕ))) :
    1 ≤ ∑ i ∈ range m, fee (2^(i+k)) (W (i+k)) :=
  Price.finite (price hp h ht) T m ho hn

/-- On any ray with no ordered descending four, the shortest ascending
triple widths (capped by the scale) obey an inverse-square divergence law. -/
theorem divergent (hp : Function.Injective p) (h : Against p)
    (ht : ∀ i ≥ k, 0 < W i ∧ W i ≤ 2^i ∧ Gap p (2^i) (W i)) :
    ¬ Summable (fun i : ℕ => (2:ℝ)^i / (W i : ℝ)^2) := by
  intro hs
  let f (i : ℕ) : ℝ := fee (2^i) (W i)
  have he : Summable f := by
    simpa only [f,fee,Nat.cast_pow,Nat.cast_ofNat,mul_div_assoc] using
      hs.mul_left (3*1048576^2)
  exact Price.divergent hp (fun _ => by unfold fee; positivity) (price hp h ht) he

theorem gauge (hp : Function.Injective p) (h : Against p) (hW : ∀ i, 0 < W i ∧ W i ≤ 2^i)
    (hs : Summable (fun i : ℕ => (2:ℝ)^i / (W i : ℝ)^2)) (A n : ℕ) :
    ∃ k : ℕ, A ≤ k ∧ ∃ x t : ℤ, (2:ℤ)^k ≤ x ∧ 0 < t ∧ x+2*t ≤ 10*2^k ∧
      2*t < W k ∧ n ≤ p x ∧ p x < p (x+t) ∧ p (x+t) < p (x+2*t) := by
  obtain ⟨B,hB⟩ := radius hp n
  by_contra ht
  apply divergent (k := A+B) (W := W) hp h _ hs
  intro i hi
  refine ⟨(hW i).1,(hW i).2,?_⟩
  intro x t hx ht' hu hw h₁ h₂
  have := Nat.lt_two_pow_self (n := i)
  have hn := hB x (by omega)
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hx hu
  exact ht ⟨i,by omega,x,t,hx,ht',hu,hw,hn,h₁,h₂⟩

end Erdos195.Outward
