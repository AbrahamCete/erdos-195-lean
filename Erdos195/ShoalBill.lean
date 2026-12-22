import Erdos195.ShoalRoad

/-! # Charging the two kinds of loss separately -/

namespace Erdos195.Shoal
open Finset

variable {J Q R b h n H : ℕ} {u F Γ : ℕ → ℕ} {B : Tags} {E : ℝ}

theorem Road.per (w : Road J Q R u F Γ) (B : Tags) (i h : ℕ) :
    (F i:ℝ)*damage J Q R h u B i/(Q:ℝ)^i ≤ toll Q R u F i +
      ((Q:ℝ)*fan*2^h)*loadAt Γ B (J*i+h) := by
  have hp := w.big
  have hh : (2:ℝ)^J=Q := by exact_mod_cast w.width.symm
  have ht := (w.pay i).trans (w.weight (by omega : J*i ≤ J*i+h))
  have hg : (F i:ℝ)*(R:ℝ)^(u i) ≤ Γ (J*i+h) := by exact_mod_cast ht
  have hv : (Q:ℝ)^i=(Q:ℝ)^(u i)*(Q:ℝ)^(i-u i) := by
    rw [←pow_add,Nat.add_sub_of_le (w.trim i)]
  unfold damage toll loadAt
  push_cast
  rw [pow_add, pow_mul (2:ℝ),hh,mul_add,mul_add,add_div]
  apply add_le_add
  · rw [hv];apply le_of_eq;field_simp
  have hj : (0:ℝ) < Q := by positivity
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hg
    (by positivity : 0 ≤ (fan:ℝ)*volume B (J*i+h))]

theorem Road.collect (w : Road J Q R u F Γ) (hs : Small Γ B E)
    {A : ℝ} (ha : 0 ≤ A) (he : A*((Q:ℝ)*fan*2^h) ≤ E) (s : Finset ℕ)
    (ht : A*(∑ i ∈ s, toll Q R u F i) ≤ 1) :
    A*(∑ i ∈ s, (F i:ℝ)*damage J Q R h u B i/(Q:ℝ)^i) ≤ 2 := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => w.per B i h)) ha).trans ?_
  rw [sum_add_distrib,←mul_sum,mul_add,←mul_assoc]
  have hh := (mul_le_mul_of_nonneg_right he
    (sum_nonneg (fun i _ => loadAt_nonneg Γ B (J*i+h)))).trans (w.sample hs s h)
  exact (add_le_add ht hh).trans (by norm_num)

noncomputable def factor (Q H h : ℕ) : ℝ :=
  2+64*((Q:ℝ)+H)*((Q:ℝ)*fan*2^h)

theorem factor_large (Q H h : ℕ) : 1 < factor Q H h := by
  unfold factor
  exact lt_add_of_lt_of_nonneg (by norm_num) (by positivity)

theorem Road.carry (w : Road J Q R u F Γ) (hs : Small Γ B (factor Q H h))
    (hb : b ≤ n) (ht : 64*(Q:ℝ)*(∑ i ∈ Ico b (n+1), toll Q R u F i) ≤ 1)
    (hl : 64*(H:ℝ)*toll Q R u F n ≤ 1) :
    Carry Q b n (H*F n) (damage J Q R h u B) := by
  have hp := w.big
  have he (z : ℕ) (hz : z ≤ Q+H) : 64*(z:ℝ)*((Q:ℝ)*fan*2^h) ≤ factor Q H h := by
    unfold factor
    have hh : (z:ℝ) ≤ Q+H := by exact_mod_cast hz
    exact (by gcongr : 64*(z:ℝ)*((Q:ℝ)*fan*2^h) ≤ 64*((Q:ℝ)+H)*((Q:ℝ)*fan*2^h)).trans
      (le_add_of_nonneg_left (by norm_num))
  refine ⟨hp,hb,?_,?_⟩
  · have hh := w.collect hs (by positivity) (he Q (by omega)) (Ico b (n+1)) ht
    have hv : spent Q b (damage J Q R h u B) (n+1) ≤
        (Q:ℝ)*(∑ i ∈ Ico b (n+1), (F i:ℝ)*damage J Q R h u B i/(Q:ℝ)^i) := by
      unfold spent;rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [←mul_div_assoc]
      have hi : (1:ℝ) ≤ F i := by exact_mod_cast w.pos i
      gcongr
      exact le_mul_of_one_le_left (by positivity) hi
    linarith
  have hh := w.collect hs (by positivity) (he H (by omega)) {n} (by rwa [sum_singleton])
  rw [sum_singleton,←mul_div_assoc,div_le_iff₀ (by positivity)] at hh
  exact_mod_cast (by linarith : 32*((H:ℝ)*F n)*damage J Q R h u B n ≤ (Q:ℝ)^n)

end Erdos195.Shoal
