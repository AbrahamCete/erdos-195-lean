import Erdos195.SpanPace

/-! # The sub-square-root comparison budget in physical coordinates -/

namespace Erdos195.Span
open Flare Surge Tide

/-- Cost in integer powers, equivalent at positive arguments to
`t ≤ z^(1/2 − 1/(4K))`. The user of the estimate selects the units. -/
def Short (K : ℕ) (z t : ℤ) := t^(4*K) ≤ z^(2*K-1)

variable {K : ℕ} {u v X Y z t q A : ℤ}

theorem Short.weaken (h : Short K X u) (hv : 0 ≤ v) (hle : v ≤ u)
    (hx : 0 ≤ X) (hxy : X ≤ Y) : Short K Y v :=
  (pow_le_pow_left₀ hv hle _).trans (h.trans (pow_le_pow_left₀ hx hxy _))

theorem Short.bound (h : Short K X u) (hk : 0 < K) (hx : 1 ≤ X) : u ≤ X :=
  le_of_pow_le_pow_left₀ (by omega : 4*K ≠ 0) (by omega : 0 ≤ X)
    (h.trans (pow_le_pow_right₀ hx (by omega)))

theorem Short.half (h : Short K X (2*u)) (hx : 0 ≤ X) (hy : X ≤ 2*Y) :
    Short K Y u := by
  apply Int.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℤ)^(4*K))
  have hh := h.trans (pow_le_pow_left₀ hx hy _)
  rw [mul_pow,mul_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega))
      (pow_nonneg (by omega : 0 ≤ Y) _))

private theorem total (hk : threshold ≤ K) (hv : 1 ≤ v)
    (hx : 1 ≤ X) (hc : u^(32*K) ≤ X) (hw : v^(32*K) ≤ X^(16*K-9)) :
    Short K X (u*v) := by
  unfold Short
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (pow_nonneg (by omega : 0 ≤ X) _)
  have h := mul_le_mul hc hw (pow_nonneg (by omega) _) (by omega)
  rw [←pow_succ',show 16*K-9+1=(2*K-1)*8 by unfold threshold at hk;omega] at h
  rw [←pow_mul,←pow_mul,show 4*K*8=32*K by omega,mul_pow]
  exact h

/-- No short inward triple on a paid progression supplies local
comparisons over six times the full height of its base point. -/
theorem cover {p : Ranking} {j : ℕ} {r x : ℤ}
    (hp : Function.Injective p) (h4 : FourFree p) (hk : threshold ≤ K)
    (he : X = 2^j*x+r) (hx : 1 ≤ X) (ha : 1 ≤ A)
    (hc : (2*10^23*A*2^j)^(32*K) ≤ X)
    (hf : ∀ z t : ℤ, X ≤ 2*z → 0 < t → 2^j ∣ t → Short K z (A*t) → ¬ Desc p z t) :
    ∃ (D : ℤ) (n : ℕ), 6*X ≤ 2^j*D ∧ Access (Erdos195.zoom p j r) (x-100) n D := by
  obtain ⟨L,n,v,hk',hd,ht,hv,hw⟩ := pace hk hx
  let W := 57000*(4096*(2:ℤ)^n)
  have hq : (1:ℤ) ≤ 2^j := one_le_pow₀ (by decide)
  have hb : Short K X (2*(A*(2^j*W))) := by
    apply (total hk hv hx hc hw).weaken (by unfold W;positivity) _
      (by omega) le_rfl
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ A*2^j)]
  have he' : 2*(2^j*W) ≤ X := by
    have := le_mul_of_one_le_left (by unfold W;positivity : (0:ℤ) ≤ 2^j*W) ha
    have := hb.bound (by unfold threshold at hk;omega) hx
    omega
  refine ⟨6*X,n+2,le_mul_of_one_le_left (by omega) hq,screen (zoom_inj hp _ _)
    (affine_free h4 _ _) hk' hd ?_⟩
  intro a t ha' ht' hu h
  let Z := 2^j*a+r
  have hz : X ≤ 2*Z := by
    change x-W ≤ a at ha'
    have hh := mul_le_mul_of_nonneg_left ha' (by positivity : (0:ℤ) ≤ 2^j)
    rw [mul_sub] at hh
    unfold Z;omega
  apply hf Z (2^j*t) hz (by positivity) (dvd_mul_right _ _)
  · apply (hb.half (by omega) hz).weaken (by positivity) _ (by omega) le_rfl
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by omega)) (by omega)
  · unfold Desc Erdos195.zoom at h
    simpa only [Desc,Z,show 2^j*(a+2*t)+r=2^j*a+r+2*(2^j*t) by ring,
      show 2^j*(a+t)+r=2^j*a+r+2^j*t by ring] using h

end Erdos195.Span
