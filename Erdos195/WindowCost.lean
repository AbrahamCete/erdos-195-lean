import Erdos195.InwardFunds

/-! # The spatial cost of quadratic transport

The least dyadic row length whose square spans the route, in grid
units, overshoots by less than a factor four. In physical coordinates
that bounds the square of a local window by a constant times du.
-/

namespace Erdos195.Inward

private theorem dyadic_row {d u : ℤ} (hd : 1 ≤ d) (hu : d ≤ u) :
    ∃ n : ℕ, 2*u ≤ d*2^n*2^n ∧ d*2^n*2^n ≤ 8*u := by
  have hex : ∃ n : ℕ, 2*u ≤ d*2^n*2^n := by
    let j := (2*u).natAbs
    have hh : (j:ℤ) < 2^j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
    have h₀ : 0 ≤ (2:ℤ)^j := by positivity
    have := le_mul_of_one_le_left h₀ hd
    have := le_mul_of_one_le_right (show 0 ≤ d*2^j by positivity)
      (one_le_pow₀ (by decide : (1:ℤ) ≤ 2) (n := j))
    exact ⟨j,by unfold j at *; omega⟩
  let n := Nat.find hex
  have hh : 2*u ≤ d*2^n*2^n := Nat.find_spec hex
  have hn : n ≠ 0 := by
    intro he
    rw [he,pow_zero,mul_one,mul_one] at hh
    omega
  have h := Nat.find_min hex (m := n-1) (show n-1 < n by omega)
  refine ⟨n,hh,?_⟩
  rw [show d*2^n*2^n = 4*(d*2^(n-1)*2^(n-1)) by
    rw [show (2:ℤ)^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    ring]
  omega

theorem window_cost (K : ℕ) {C L : ℤ} (hc : 1000 ≤ C) (hl : 1 ≤ L) :
    ∃ A : ℤ, 1000 ≤ A ∧ ∀ d u : ℤ, 1 ≤ d → A*d^(K+1) ≤ u →
      ∃ n : ℕ, 2*u ≤ d*2^n*2^n ∧ C*d*(L*2^n) ≤ u ∧
        ∀ h w : ℤ, u ≤ 2*h → 0 ≤ w → w ≤ C*d*(L*2^n) → Cap K h w := by
  let B := 8*C*C*L*L
  have hb : 1000 ≤ B := by
    have hc' : 1 ≤ C := by omega
    exact hc.trans (le_trans (show C ≤ 8*C by omega)
      ((le_mul_of_one_le_right (by positivity) hc').trans
        ((le_mul_of_one_le_right (by positivity) hl).trans
          (le_mul_of_one_le_right (by positivity) hl))))
  have hA := le_self_pow₀ (show 1 ≤ 2*B by omega) (show K+1 ≠ 0 by omega)
  refine ⟨(2*B)^(K+1),by omega,fun d u hd hu => ?_⟩
  rw [← mul_pow] at hu
  let D := 2*B*d
  have h₁ := le_mul_of_one_le_right (show 0 ≤ 2*B by omega) hd
  have h₂ := le_mul_of_one_le_left (show 0 ≤ d by omega) (show 1 ≤ 2*B by omega)
  have he : 2 ≤ D := by unfold D; omega
  have hp := (le_self_pow₀ (show 1 ≤ D by omega) (show K+1 ≠ 0 by omega)).trans hu
  have hdu : d ≤ u := h₂.trans hp
  have hbu : B*d ≤ u := by unfold D at hp; rw [mul_assoc] at hp; omega
  obtain ⟨n,hn,h₃⟩ := dyadic_row hd hdu
  have hs : (C*d*(L*2^n))^2 ≤ B*d*u := by
    calc
      _ = C*C*L*L*d*(d*2^n*2^n) := by ring
      _ ≤ C*C*L*L*d*(8*u) := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = B*d*u := by unfold B; ring
  have hu' : 0 ≤ u := by omega
  have hw : C*d*(L*2^n) ≤ u :=
    (sq_le_sq₀ (by positivity) hu').mp (hs.trans (by
      rw [sq]; exact mul_le_mul_of_nonneg_right hbu hu'))
  refine ⟨n,hn,hw,fun h w hh hw' hw'' => .inr (fun m hm => ?_)⟩
  have hm' : D^m ≤ h := by
    have h₄ := (pow_le_pow_right₀ (show 1 ≤ D by omega)
      (show m+1 ≤ K+1 by omega)).trans hu
    rw [pow_succ] at h₄
    have := mul_le_mul_of_nonneg_left he (show 0 ≤ D^m by positivity)
    omega
  have hs' : w^2 ≤ D*h := by
    calc
      _ ≤ (C*d*(L*2^n))^2 := (sq_le_sq₀ hw' (by positivity)).mpr hw''
      _ ≤ B*d*u := hs
      _ ≤ B*d*(2*h) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = D*h := by unfold D; ring
  rw [pow_mul,pow_succ h m]
  have h₅ := pow_le_pow_left₀ (sq_nonneg w) hs' m
  rw [mul_pow] at h₅
  have hh' : 0 ≤ h := by omega
  exact h₅.trans ((mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ h^m)).trans_eq (mul_comm _ _))

end Erdos195.Inward
