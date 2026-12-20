import Erdos195.OutwardBlock
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The inverse-square price of an empty window -/

namespace Erdos195.Outward

open Finset

noncomputable def density (p : Ranking) (T X : ℕ) : ℝ :=
  (mass p T (2*X) (2*X) : ℝ) / (2*X)

noncomputable def fee (X W : ℕ) : ℝ := 3 * 1048576^2 * X / (W:ℝ)^2

variable {p : Ranking} {X W k : ℕ}

theorem density_le (p : Ranking) (T : ℕ) (hx : 0 < X) : density p T X ≤ 1 := by
  rw [density,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast mass_bound p T (2*X) (2*X)

private theorem bill {a b d x w : ℝ} (hd : 0 ≤ d) (hx : 0 < x) (hw : 0 < w)
    (h : 2*a ≤ b+3*d*d) (hcost : d*w ≤ 2097152*x) :
    a/(2*x) ≤ b/(4*x) + 3*1048576^2*x/w^2 := by
  have hh := pow_le_pow_left₀ (by positivity) hcost 2
  have hs := mul_le_mul_of_nonneg_right h (sq_nonneg w)
  field_simp
  linarith

theorem toll (hp : Function.Injective p) (h : Against p) (g : Gap p X W)
    (hx : X = 2^k) (hw : W ≤ X) (hw' : 0 < W) (T : ℕ) :
    density p T X ≤ density p T (2*X) + fee X W := by
  have h₀ : 0 < X := by omega
  by_cases hmin : W < 524288
  · have hs : 1 ≤ fee X W := by
      rw [fee,le_div_iff₀ (by positivity),one_mul]
      have h₁ : (W:ℝ) ≤ 524288 := by exact_mod_cast hmin.le
      have h₂ : (1:ℝ) ≤ X := by exact_mod_cast h₀
      have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
      linarith
    have ht : 0 ≤ density p T (2*X) := by unfold density; positivity
    exact (density_le p T h₀).trans (hs.trans (le_add_of_nonneg_left ht))
  let m := Nat.log 2 (W / 524288)
  let M := 2^m
  have hM : 524288*M ≤ W := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 524288)).mp
      (Nat.pow_log_le_self _ (by omega))
  have hM' : W ≤ 1048576*M := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (W / 524288)
    rw [pow_succ] at ht
    change W / 524288 < M * 2 at ht
    omega
  have hm : m ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by
    change M ≤ 2^k
    omega)
  obtain ⟨r,hr⟩ : M ∣ 2*X := by
    rw [hx]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hm) _
  have he : r*M = 2*X := by rw [hr,mul_comm]
  have ho := octave hp h g hw (m := m) rfl hM he T
  have hc : r*W ≤ 2097152*X := by
    have hu := Nat.mul_le_mul_left r hM'
    rw [show r*(1048576*M) = 1048576*(r*M) by ring,he] at hu
    omega
  unfold density fee
  rw [show 2*(2*X) = 4*X by omega,Nat.cast_mul,Nat.cast_ofNat,
    show (2:ℝ)*(2*(X:ℝ)) = 4*X by ring]
  exact bill (d := r) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast ho) (by exact_mod_cast hc)

end Erdos195.Outward
