import Erdos195.SpiralWheel

/-!
# Detect a short period on a lane with few backward edges
-/

namespace Erdos195.Spiral
open Finset AddChar ZMod Ripple
noncomputable section

variable {m : ℕ} [NeZero m] {p : ZMod m → ℕ} {D c : ℕ} {r : ZMod m}

theorem orbit_bound (h : Function.Bijective (wheel (N := m) D c))
    (few : toll * (debt p (wheel D c)).card < m) (t : ℕ)
    (strong : threshold/2 < ‖fourier (cut p t) r‖)
    {i : ℕ} (hi : i < horizon) :
    threshold/4 ≤ ‖fourier (cut p t) ((D:ZMod m)^i*r)‖ := by
  let z := stdAddChar ((↑(c*wind D i) : ZMod m)*r)
  have w := (norm_sub_norm_le (fourier (cut p t) r)
    (z*fourier (cut p t) ((D:ZMod m)^i*r))).trans (twirl p h t r i)
  have E : ‖z‖ = 1 := Circle.norm_coe _
  rw [norm_mul,E,one_mul] at w
  have B : (toll:ℝ) * (debt p (wheel D c)).card < (m:ℝ) := by exact_mod_cast few
  have C : (i:ℝ) ≤ horizon := by exact_mod_cast hi.le
  have J := mul_le_mul_of_nonneg_right C
    (Nat.cast_nonneg (α := ℝ) (debt p (wheel D c)).card)
  have e : 2 * (i:ℝ) * (debt p (wheel D c)).card / m ≤ threshold/4 := by
    apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))).mpr
    norm_num [toll,horizon,threshold] at B J ⊢
    linarith only [B,J,Nat.cast_nonneg (α := ℝ) m]
  linarith only [strong,w,e]

theorem collide (h : Function.Bijective (wheel (N := m) D c))
    (few : toll * (debt p (wheel D c)).card < m) (t : ℕ)
    (strong : threshold/2 < ‖fourier (cut p t) r‖) :
    ¬Set.InjOn (fun i : ℕ => (D:ZMod m)^i*r) (range horizon) := by
  intro hi
  have bound : (horizon:ℝ) * (threshold / 4)^2 ≤ 1 := by
    calc
      _ = ∑ _i ∈ range horizon, (threshold / 4)^2 := by simp
      _ ≤ ∑ i ∈ range horizon, ‖fourier (cut p t) ((D:ZMod m)^i*r)‖^2 := by
        apply sum_le_sum
        exact fun _ u => pow_le_pow_left₀ (by unfold threshold; norm_num)
          (orbit_bound h few t strong (mem_range.mp u)) _
      _ = ∑ a ∈ (range horizon).image (fun i => (D:ZMod m)^i*r),
          ‖fourier (cut p t) a‖^2 := by rw [sum_image hi]
      _ ≤ ∑ a, ‖fourier (cut p t) a‖^2 := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ 1 := budget p t
  norm_num [threshold,horizon] at bound

omit [NeZero m] in
theorem period (hd : 1 < D) (mu : Function.Injective ((D:ZMod m)* ·))
    (col : ¬Set.InjOn (fun i : ℕ => (D:ZMod m)^i*r) (range horizon)) :
    ∃ i : ℕ, 0 < i ∧ i < horizon ∧ addOrderOf r ∣ D^i-1 := by
  by_contra hn
  apply col
  intro i hi j hj e
  have same {a b : ℕ} (lt : a < b) (hb : b < horizon)
      (h : (D:ZMod m)^a*r = (D:ZMod m)^b*r) : False := by
    apply hn
    refine ⟨b-a,by omega,by omega,(returns hd).mpr ?_⟩
    apply mu.iterate a
    rw [plain,plain,← mul_assoc,← pow_add,Nat.add_sub_of_le lt.le,h]
  rcases lt_trichotomy i j with l|l|l
  · exact (same l (mem_range.mp hj) e).elim
  · exact l
  · exact (same l (mem_range.mp hi) e.symm).elim

end
end Erdos195.Spiral
