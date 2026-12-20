import Erdos195.ShortBlock
import Erdos195.OutwardSeries

/-! # The short-triple price and the logarithmic divergence theorem -/

namespace Erdos195.Short

open Outward

variable {p : Ranking} {X W k : ℕ}

noncomputable def fee (k W : ℕ) : ℝ := 3145728 * (k+1:ℝ) / W

private theorem bill {a b d x w k : ℝ} (hx : 0 < x) (hw : 0 < w)
    (h : 2*a ≤ b+3072*d) (hcost : d*w ≤ 4096*k*x) :
    a/(2*x) ≤ b/(4*x) + 3145728*k/w := by
  have := mul_le_mul_of_nonneg_right h hw.le
  field_simp
  linarith

theorem toll (hp : Function.Injective p) (g : Empty p X W)
    (hx : X = 2^k) (hw : W ≤ X) (hw' : 0 < W) (T : ℕ) :
    density p T X ≤ density p T (2*X) + fee k W := by
  have h₀ : 0 < X := by omega
  by_cases hmin : W < 1024*(k+1)
  · have hs : 1 ≤ fee k W := by
      rw [fee,le_div_iff₀ (by positivity),one_mul]
      have h₁ : (W:ℝ) ≤ 1024*(k+1) := by exact_mod_cast hmin.le
      linarith
    have ht : 0 ≤ density p T (2*X) := by unfold density; positivity
    exact (density_le p T h₀).trans (hs.trans (le_add_of_nonneg_left ht))
  let m := Nat.log 2 (W / (1024*(k+1)))
  let D := 2^m
  have hd : 0 < D := by unfold D; positivity
  have hD : 1024*(k+1)*D ≤ W := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 1024*(k+1))).mp
      (Nat.pow_log_le_self _ (Nat.div_pos (by omega) (by positivity)).ne')
  have hD' : W ≤ 2048*(k+1)*D := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (W / (1024*(k+1)))
    rw [pow_succ,Nat.div_lt_iff_lt_mul (by positivity)] at ht
    rw [show 2048*(k+1)*D = D*2*(1024*(k+1)) by ring]
    exact ht.le
  have h₁ : 512*D ≤ X := by
    have := Nat.mul_le_mul_right D (show 512 ≤ 1024*(k+1) by omega)
    omega
  have hm : 9+m ≤ k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add,← hx]
    exact h₁
  let S := 2^(k-9)
  have he : X = 512*S := by
    unfold S
    calc
      X = 2^(9+(k-9)) := by rw [show 9+(k-9) = k by omega,hx]
      _ = _ := by rw [pow_add]; rfl
  have hdv : D ∣ S := pow_dvd_pow _ (show m ≤ k-9 by omega)
  have h₃ : (4:ℤ)*D*(k+1) ≤ W := by
    have : 1024*((k:ℤ)+1)*D ≤ W := by exact_mod_cast hD
    have := mul_pos (show (0:ℤ) < k+1 by positivity) (show (0:ℤ) < D by positivity)
    linarith
  have blk : Block p X k D m S :=
    ⟨hp,g.2.restrict le_rfl le_rfl h₃,hx,flat hp g.1 hw hD hd,rfl,he,by omega,hdv⟩
  obtain ⟨r,hr⟩ : D ∣ 2*X := by
    rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdv _) _
  have he' : r*D = 2*X := by rw [hr,mul_comm]
  have ho := blk.octave he' T
  have hc : r*W ≤ 4096*(k+1)*X := by
    have hu := Nat.mul_le_mul_left r hD'
    rw [show r*(2048*(k+1)*D) = 2048*(k+1)*(r*D) by ring,he'] at hu
    exact hu.trans_eq (by ring)
  unfold density fee
  rw [show 2*(2*X) = 4*X by omega,Nat.cast_mul,Nat.cast_ofNat,
    show (2:ℝ)*(2*(X:ℝ)) = 4*X by ring]
  exact bill (d := r) (by positivity) (by positivity)
    (by exact_mod_cast ho) (by exact_mod_cast hc)

variable {w : ℕ → ℕ}

theorem price (hp : Function.Injective p)
    (ht : ∀ i ≥ k, 0 < w i ∧ w i ≤ 2^i ∧ Empty p (2^i) (w i)) :
    Price p k (fun i => fee i (w i)) := by
  intro i hi T
  obtain ⟨hl,hu,hg⟩ := ht i hi
  exact toll hp hg rfl hu hl T

/-- On any ray, a bound excluding both short dyadic-step triples and
fours of small dyadic part satisfies a weighted divergence law. -/
theorem divergent (hp : Function.Injective p)
    (ht : ∀ i ≥ k, 0 < w i ∧ w i ≤ 2^i ∧ Empty p (2^i) (w i)) :
    ¬ Summable (fun i : ℕ => ((i:ℝ)+1) / w i) := by
  intro hs
  apply Price.divergent hp (fun i => by unfold fee; positivity) (price hp ht)
  simpa only [fee,mul_div_assoc] using hs.mul_left 3145728

end Erdos195.Short
