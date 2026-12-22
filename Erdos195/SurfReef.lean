import Erdos195.SurfRebate

/-! # Counting the newly early lanes that have not stopped -/

namespace Erdos195.Surf
open Erdos195.Span Finset Flare Rill

variable {b n i h : ℕ} {C : ℝ} {Z : Stop} {A : ℤ → Prop} {p : Ranking}

theorem radix (i : ℕ) : (2:ℤ)^(3*i)=8^i := by rw [pow_mul];rfl

theorem Plan.count (v : Plan b h C) (hp : Function.Injective p) (h4 : FourFree p)
    (w : Veil p Z 0 (3*n) h)
    (g : Gain (Earlier p) (8^n) A) (ha : ∀ x, A x → ¬Z.mark (3*n) x) :
    frac (3*n) A ≤ loss b h C Z n := by
  induction n generalizing p Z A with
  | zero => exact (frac_le _ _).trans (loss_trivial v.positive (Nat.zero_le _))
  | succ n ih =>
    by_cases hw : n+1 ≤ b
    · exact (frac_le _ _).trans (loss_trivial v.positive hw)
    by_cases h₀ : ∃ x, Z.mark 0 x
    · obtain ⟨x,hx⟩ := h₀
      rw [frac_none (fun y _ hy =>
        ha y hy (Z.grow (Nat.zero_le _) (Z.tile _ (by simp) hx)))]
      exact loss_pos v.positive _ _ _ _
    have hz : hit Z 0 = 0 := frac_none (fun x _ hx => h₀ ⟨x,hx⟩)
    rw [pow_succ'] at g
    have hh (r : ℤ) (hr : r ∈ row (2^3)) :
        frac (3*n) (fun x => A (r+2^3*x)) ≤ loss b h C (Z.part 3 r) n := by
      obtain ⟨hl,hu⟩ := mem_row.mp hr
      have hw : Veil p Z 0 (3+3*n) h := by rw [show 3+3*n=3*(n+1) by omega];exact w
      apply ih (laneInj hp r (by decide)) (laneFree h4 r _) (hw.down hl) (g.sub hl hu)
      intro x hx
      rw [Stop.part_mark,add_comm (_ * x),show 3+3*n=3*(n+1) by omega]
      exact ha _ hx
    rw [show 3*(n+1) = 3+3*n by omega,frac_split]
    by_cases ht : bill C h (n+1) * hit Z (n+1+h) ≤ 1
    · obtain ⟨r,hr,hg⟩ := (v.works hp h4 (by omega) w ht).miss g
      apply le_trans _ (loss_spare v.positive hr)
      apply avg_mono
      intro y hy
      split
      · next he =>
        subst y
        have hv : frac (3*n) (fun x => A (r+2^3*x)) = 0 := by
          apply frac_none
          intro x _ hx
          apply hg _ hx
          obtain ⟨_,_⟩ := mem_row.mp hr
          omega
        rw [hv,zero_add]
        exact extra_pos v.positive _ _ _ _
      exact hh y hy
    exact (avg_mono hh).trans (loss_full hz (lt_of_not_ge ht))

end Erdos195.Surf
