import Erdos195.ShoalBridge
import Erdos195.BranchRate

/-! # A general alphabet and scale schedule

F is the extra reach at a given block width, Γ the weight at a
given binary resolution. The choice of u trades the decay of the
tag-free part against the cost per exceptional tag.
-/

namespace Erdos195.Shoal
open Finset Filter

noncomputable def toll (Q R : ℕ) (u F : ℕ → ℕ) (i : ℕ) : ℝ :=
  (F i:ℝ)*(R:ℝ)^(u i)/(Q:ℝ)^(u i)

noncomputable def loadAt (Γ : ℕ → ℕ) (B : Tags) (i : ℕ) : ℝ :=
  (Γ i:ℝ)*volume B i/2^i

def Small (Γ : ℕ → ℕ) (B : Tags) (E : ℝ) :=
  ∀ s : Finset ℕ, E*(∑ i ∈ s, loadAt Γ B i) ≤ 1

structure Road (J Q R : ℕ) (u F Γ : ℕ → ℕ) : Prop where
  big : 1 < Q
  width : Q=2^J
  words : (J+1)^2 ≤ R
  base : 2 ≤ R
  trim : ∀ i, u i ≤ i
  pos : ∀ i, 1 ≤ F i
  bigger : Monotone F
  ratio : ∀ i, F (i+1) ≤ Q*F i
  weight : Monotone Γ
  pay : ∀ i, F i*R^(u i) ≤ Γ (J*i)
  total : Summable (toll Q R u F)

variable {J Q R b h n : ℕ} {u F Γ : ℕ → ℕ} {B : Tags} {E : ℝ}

theorem loadAt_nonneg (Γ : ℕ → ℕ) (B : Tags) (i : ℕ) : 0 ≤ loadAt Γ B i := by
  unfold loadAt;positivity

theorem Road.bits (w : Road J Q R u F Γ) : 0 < J := by
  by_contra! h
  have he := w.width
  rw [show J=0 by omega,pow_zero] at he
  have := w.big
  omega

theorem Road.weighs (w : Road J Q R u F Γ) (i : ℕ) : 1 ≤ Γ i := by
  have he := w.pay 0
  rw [Nat.mul_zero,show u 0=0 from Nat.eq_zero_of_le_zero (w.trim 0),pow_zero,mul_one] at he
  exact ((w.pos 0).trans he).trans (w.weight (Nat.zero_le _))

theorem Small.clear (hg : 1 ≤ Γ 0) (he : 1 < E)
    (hs : Small Γ B E) : B 0 = ∅ := by
  have hh := hs {0}
  simp only [sum_singleton,loadAt,pow_zero,div_one,volume,Nat.zero_add,range_one] at hh
  by_contra hn
  have hl : (1:ℝ) ≤ ((B 0).card:ℝ) :=
    by exact_mod_cast (show 1 ≤ (B 0).card from card_pos.mpr (nonempty_iff_ne_empty.mpr hn))
  have hg : (1:ℝ) ≤ Γ 0 := by exact_mod_cast hg
  exact he.not_ge ((le_mul_of_one_le_right (by linarith : 0 ≤ E)
    (one_le_mul_of_one_le_of_one_le hg hl)).trans hh)

theorem Road.clear (w : Road J Q R u F Γ) (he : 1 < E)
    (hs : Small Γ B E) : B 0 = ∅ := hs.clear (w.weighs _) he

theorem Road.enough (w : Road J Q R u F Γ) (A : ℝ) :
    ∃ b : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, b ≤ i) →
      A * (∑ i ∈ s, toll Q R u F i) ≤ 1 := by
  obtain ⟨t,ht⟩ := summable_iff_vanishing.mp (w.total.mul_left A) (Set.Iio 1)
    (Iio_mem_nhds (by norm_num))
  refine ⟨t.sup id+1,fun s hs => ?_⟩
  rw [mul_sum]
  apply le_of_lt
  apply ht
  exact disjoint_left.mpr fun i hi hi' =>
    (show t.sup id < i from hs i hi).not_ge (le_sup (f := id) hi')

theorem Road.sample (w : Road J Q R u F Γ) (hs : Small Γ B E) (s : Finset ℕ) (h : ℕ) :
    E*(∑ i ∈ s, loadAt Γ B (J*i+h)) ≤ 1 := by
  have hi : Function.Injective (fun i => J*i+h) := fun _ _ he =>
    Nat.eq_of_mul_eq_mul_left w.bits (Nat.add_right_cancel he)
  have he := hs (s.image fun i => J*i+h)
  rw [sum_image hi.injOn] at he
  exact he

end Erdos195.Shoal
