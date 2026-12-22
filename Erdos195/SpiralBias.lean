import Erdos195.SpiralPulse

/-!
# An unconditional affine estimate once the newly visible primes are absent
-/

namespace Erdos195.Spiral
open Finset AddChar ZMod Ripple
noncomputable section

/-- All short-order primes in this lane already divide the multiplier
minus one. On those primes the translation must remain nonzero. -/
def Prepared (m D c : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ m → ∀ i : ℕ, 0 < i → i < horizon → q ∣ D^i-1 →
    Odd q ∧ q ∣ D-1 ∧ ¬q ∣ c

def price (D : ℕ) : ℕ := toll + 10^22 * (D^horizon)^2

variable {m : ℕ} [NeZero m] {p : ZMod m → ℕ} {D c : ℕ} {r : ZMod m}

private theorem estimate {R D m E : ℕ} {z : ℝ} (pos : 0 < m)
    (hi : R ≤ D^horizon)
    (strong : threshold/2 < z)
    (w : z ≤ R * (2 * (R.totient:ℝ) * E / m)) :
    m ≤ price D * E := by
  let V := D^horizon
  have B : (R:ℝ) ≤ V := by exact_mod_cast hi
  have G : (R.totient:ℝ) ≤ V := by exact_mod_cast (Nat.totient_le R).trans hi
  have zpos : (0:ℝ) < m := by exact_mod_cast pos
  have e : threshold/2 * m < (V:ℝ) * (2 * (V:ℝ) * E) := by
    rw [← mul_div_assoc] at w
    apply lt_of_lt_of_le ((lt_div_iff₀ zpos).mp (lt_of_lt_of_le strong w))
    exact mul_le_mul B (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
      (by positivity) (by positivity)
  have f : (m:ℝ) ≤ (10:ℝ)^22 * (V:ℝ)^2 * E := by
    unfold threshold at e
    linarith only [e,Nat.cast_nonneg (α := ℝ) m]
  exact (show m ≤ 10^22 * V^2 * E by exact_mod_cast f).trans
    (Nat.mul_le_mul_right E (Nat.le_add_left _ _))

theorem ample (hp : Function.Injective p) (large : 8192 ≤ m)
    (safe : Safe p) (hd : 1 < D) (co : D.Coprime m) (prep : Prepared m D c)
    (mu : Function.Injective ((D:ZMod m) * ·))
    (h : Function.Bijective (wheel (N := m) D c)) :
    m ≤ price D * (debt p (wheel D c)).card := by
  by_cases few : toll * (debt p (wheel D c)).card < m
  · obtain ⟨t,r,hr,w⟩ := rank_bias hp large safe
    obtain ⟨i,hi,hu,fix⟩ := period hd mu (collide h few t w)
    let R := addOrderOf r
    have big : 1 < R := by
      by_contra! e
      have u : addOrderOf r ∣ 1 := by
        have l := addOrderOf_pos r
        exact dvd_of_eq (show R = 1 by unfold R at *; omega)
      exact hr (by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp u)
    have small : R ≤ D^horizon :=
      (Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hi.ne' hd)) fix).trans
        ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) hu.le))
    have pc : D.Coprime R := co.of_dvd_right order_divides
    have f : (D:ZMod m)^R.totient*r = r :=
      (returns hd).mp ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0 < D))).mp
        (Nat.ModEq.pow_totient pc).symm)
    have A := twirl p h t r R.totient
    rw [f] at A
    have E := phase hd big rfl (c := c) (r := r)
      (fun q pr qr => prep q pr (dvd_trans qr order_divides) i hi hu (dvd_trans qr fix))
      (fourier (cut p t) r)
    exact estimate (by omega) small w (E.trans (mul_le_mul_of_nonneg_left A
      (Nat.cast_nonneg _)))
  exact (not_lt.mp few).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end
end Erdos195.Spiral
