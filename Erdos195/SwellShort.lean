import Erdos195.SwellFleet

/-! # Converting the geometric aperture to the strict sub-square test -/

namespace Erdos195.Swell
open Erdos195.Span Shoal Tide

private theorem scale_bits (j : ℕ) :
    j*(4*notch) ≤ (j+j/(notch-1)+j+1)*(2*notch-1) := by
  unfold notch;omega

private theorem endpoint {C : ℤ} (hc : 1 ≤ C) (j : ℕ) :
    Short notch (C^4*2^(j+j/(notch-1)+j+1)) (C*2^j) := by
  unfold Short
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ hc (by unfold notch;omega))
    (pow_le_pow_right₀ (by decide) (scale_bits j)) (by positivity) (by positivity)

def wide (L : ℕ) (d z : ℤ) := 2*(L*(d*z).natAbs+1)^4

theorem narrow {L j : ℕ} {d z X : ℤ} (hd : 0 < d) (ho : z%2 = 1)
    (hx : (wide L d z:ℤ)*gear j*|d*(z*2^j)| ≤ X) :
    Short notch X (L*|d*(z*2^j)|) := by
  have hp : (1:ℤ) ≤ |d*z| := abs_pos.mpr (mul_ne_zero hd.ne' (by omega))
  let C := (L:ℤ)*|d*z|+1
  have hh : 1 ≤ C := le_add_of_nonneg_left (by positivity)
  have he : |d*(z*2^j)| = |d*z| * 2^j := by rw [←mul_assoc,abs_mul,abs_of_pos (by positivity : 0<(2:ℤ)^j)]
  rw [he] at hx ⊢
  apply (endpoint hh j).weaken (by positivity) _ (by positivity)
  · refine le_trans ?_ hx
    have hg : (wide L d z:ℤ) = 2*C^4 := by simp [wide,C]
    rw [hg,gear,pow_succ' (2:ℤ),pow_add (2:ℤ) (j+_),Nat.cast_pow,Nat.cast_ofNat]
    have := mul_le_mul_of_nonneg_left (show 2^j ≤ |d*z| * 2^j from
      le_mul_of_one_le_left (by positivity) hp)
      (by positivity : 0 ≤ 2*C^4*2^(j+j/(notch-1)))
    exact le_trans (by apply le_of_eq;ring) this
  · rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold C;omega) (by positivity)

def swath (p : Ranking) (r d z : ℤ) (L N : ℕ) : Pattern := fun j y =>
  let x := r+d*y
  let t := d*(z*2^j)
  0 < x*z ∧ Short notch |x| (L*|t|) ∧ N ≤ p (x+2*t) ∧ Desc p x t

def Deep (p : Ranking) (K : ℕ) (r d z : ℤ) :=
  ∀ L N, Crest K (swath p r d z L N)

def Ocean (p : Ranking) (K : ℕ) (r d z : ℤ) :=
  ∀ (a : ℤ) (i : ℕ), d ∣ a-r → Deep p K a (d*2^i) z

variable {J R K : ℕ} {p : Ranking} {r d z : ℤ}

theorem deep (t : Fleet p (dial R J K) gear r d z)
    (hr : 2 ≤ R) (hk : 0 < K) (hd : 0 < d) (ho : z%2 = 1) : Deep p K r d z := by
  intro L N
  refine Thick.crest (J := J) ?_ hr hk
  apply (t (wide L d z) N).mono
  rintro j y ⟨hx,hL,hn,ha⟩
  exact ⟨hx,narrow hd ho hL,hn,ha⟩

theorem Deep.many (t : Deep p (2*K) r d z) (hk : 0 < K) (L N M I : ℕ) :
    ∃ j : ℕ, I ≤ j ∧ (M*2^j)^K < (j+1)^(K+1)*(sites (swath p r d z L N) j).card^K :=
  (t L N).many hk M I

theorem Ocean.base (t : Ocean p K r d z) : Deep p K r d z := by
  simpa only [pow_zero,mul_one] using t r 0 (by simp)

end Erdos195.Swell
