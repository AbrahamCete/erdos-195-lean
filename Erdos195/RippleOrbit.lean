import Erdos195.RippleDrift

/-!
# Many backwards edges, unless the rank signal has short orbit

The constants are absolute. No limiting or asymptotic argument is
used. The orbit length threshold is stated once, not as the size of
any computed table.
-/

namespace Erdos195.Ripple
open Finset
noncomputable section

def horizon : ℕ := 10^42
def toll : ℕ := 10^65

variable {N : ℕ} [NeZero N] {p : ZMod N → ℕ} {d r : ZMod N}

def Long (d : ZMod N) : Prop :=
  ∀ r : ZMod N, r ≠ 0 → Set.InjOn (fun i : ℕ => d^i*r) (range horizon)

theorem loss_bound (few : toll * (debt p (d * ·)).card < N)
    (i : ℕ) (hi : i < horizon) : i * loss p d ≤ threshold / 4 := by
  have B : (toll:ℝ) * (debt p (d * ·)).card < (N:ℝ) := by exact_mod_cast few
  have C : (i:ℝ) ≤ horizon := by exact_mod_cast hi.le
  have E := mul_le_mul_of_nonneg_right C
    (Nat.cast_nonneg (α := ℝ) (debt p (d * ·)).card)
  unfold loss
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))).mpr
  norm_num [toll,horizon,threshold] at B E ⊢
  linarith only [B,E,Nat.cast_nonneg (α := ℝ) N]

theorem short_signal (h : Function.Bijective (d * ·))
    (few : toll * (debt p (d * ·)).card < N) (t : ℕ)
    (strong : threshold/2 < ‖fourier (cut p t) r‖) :
    ¬Set.InjOn (fun i : ℕ => d^i*r) (range horizon) := by
  intro hi
  have bound : (horizon:ℝ) * (threshold / 4)^2 ≤ 1 := by
    calc
      _ = ∑ _i ∈ range horizon, (threshold / 4)^2 := by simp
      _ ≤ ∑ i ∈ range horizon, ‖fourier (cut p t) (d^i*r)‖^2 := by
        apply sum_le_sum
        intro i he
        apply pow_le_pow_left₀ (by unfold threshold; norm_num)
        linarith only [strong,loss_bound few i (mem_range.mp he),iterated p h t r i]
      _ = ∑ a ∈ (range horizon).image (fun i => d^i*r), ‖fourier (cut p t) a‖^2 :=
        by rw [sum_image hi]
      _ ≤ ∑ a, ‖fourier (cut p t) a‖^2 := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ 1 := budget p t
  norm_num [threshold,horizon] at bound

/-- Dichotomy for every multiplier, including every odd modulus under doubling. -/
theorem resonance (hp : Function.Injective p) (large : 8192 ≤ N) (safe : Safe p)
    (h : Function.Bijective (d * ·)) (few : toll * (debt p (d * ·)).card < N) :
    ∃ (t : ℕ) (r : ZMod N), r ≠ 0 ∧ threshold/2 < ‖fourier (cut p t) r‖ ∧
      ¬Set.InjOn (fun i : ℕ => d^i*r) (range horizon) := by
  obtain ⟨t,r,hr,w⟩ := rank_bias hp large safe
  exact ⟨t,r,hr,w,short_signal h few t w⟩

theorem many (hp : Function.Injective p) (large : 8192 ≤ N) (safe : Safe p)
    (h : Function.Bijective (d * ·)) (long : Long d) :
    N ≤ toll * (debt p (d * ·)).card := by
  by_contra! few
  obtain ⟨_,r,hr,_,bad⟩ := resonance hp large safe h few
  exact bad (long r hr)

end
end Erdos195.Ripple
