import Erdos195.SurfWay

/-! # A late strip cannot precede a wholly early strip within linear range -/

namespace Erdos195.Surf
open Erdos195.Span Finset Flare

structure Way (B H h : ℕ) (E : ℝ) : Prop where
  positive : 2 ≤ E
  journey : ∀ {p Z n T} {L : ℤ}, Function.Injective p → FourFree p →
    Veil p Z 0 (3*n) h → E*Z.size ≤ 1 → B ≤ n → 8^B ≤ L → L ≤ H*8^n →
    (∀ x, 0 ≤ x → x < 8^B → T ≤ p x) →
    (∀ x, L-8^B ≤ x → x < L → p x < T) → False

variable {b n i h H : ℕ} {C : ℝ} {Z : Stop} {p : Ranking} {T : ℕ} {L s : ℤ}

private theorem crossings (v : Plan b h C) (hp : Function.Injective p) (h4 : FourFree p)
    (w : Veil p Z 0 (3*n) h) (hi : i ≤ n) (hs : 0 ≤ s) (T H : ℕ) :
    frac (3*n) (fun r => ¬Safe p Z T H i s r) ≤ (H:ℝ)*loss b h C Z i := by
  let P (j : ℕ) := Pass p Z T i (s+j*8^i)
  have he (r : ℤ) : (¬Safe p Z T H i s r) → ∃ j ∈ range H, P j r := by
    intro ht
    by_contra hn
    exact ht fun j hj hh => hn ⟨j,hj,hh⟩
  apply le_trans (frac_mono fun r _ => he r)
  apply le_trans (frac_ex _ _ _)
  have hh (j : ℕ) (_ : j ∈ range H) := v.pass hp h4 w hi
    (by positivity : 0 ≤ s+(j:ℤ)*8^i) T
  simpa only [card_range,nsmul_eq_mul] using
    sum_le_card_nsmul (range H) (fun j => frac (3*n) (P j)) (loss b h C Z i) hh

theorem Plan.way (v : Plan b h C) (hH : 8 ≤ H) : ∃ B E, Way B H h E := by
  obtain ⟨B,E,hE,hf⟩ := fund b h v.positive
    (by have hh : (8:ℝ) ≤ H := by exact_mod_cast hH
        linarith : 1 ≤ 2*(H:ℝ))
  refine ⟨B,E,hE,?_⟩
  intro p Z n T L hp h4 w hz hb hl hu ho he
  let P (i : ℕ) (r : ℤ) :=
    ¬Safe p Z T H i 0 r ∨ ¬Safe p Z T H i (max 0 (L-8^(i+1))) r
  let A (r : ℤ) := ∃ i ∈ Ico B (n+1), P i r
  have ha (r : ℤ) : Z.mark (3*n) r ∨ A r := by
    by_contra! h
    have hc : Clear p Z T B n H L r := by
      intro i hi
      constructor
      · exact by_contra fun hu => h.2 ⟨i,hi,.inl hu⟩
      exact by_contra fun hu => h.2 ⟨i,hi,.inr hu⟩
    exact hc.block h.1 hH hb hl hu ⟨fun x hx hh _ => ho x hx hh,fun x hx hh _ => he x hx hh⟩
  have hh : (1:ℝ) ≤ Z.share (3*n) + frac (3*n) A :=
    (frac_all (fun r _ => ha r)).symm.le.trans (frac_union _ _ _)
  have h₀ : Z.share (3*n) ≤ 1/2 := by
    linarith [Z.share_size (3*n),mul_le_mul_of_nonneg_right hE Z.size_nonneg]
  have h₁ : frac (3*n) A ≤ 1/4 := by
    apply le_trans (frac_ex _ _ P)
    apply le_trans _ (hf Z hz (n+1))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hx : i ≤ n := by have := mem_Ico.mp hi;omega
    refine le_trans (frac_union _ _ _) ?_
    have ha := crossings v hp h4 w hx (le_refl 0) T H
    have hb := crossings v hp h4 w hx (le_max_left 0 (L-8^(i+1))) T H
    linarith
  linarith

end Erdos195.Surf
