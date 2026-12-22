import Erdos195.ShoalDial

/-! # The unrounded logarithmic series and explicit counts -/

namespace Erdos195.Shoal
open Filter

/-- Distinct occupied columns at width 2^j, with a weight (j+1)^(1/K).
No multiplicities of starts in one column are counted. -/
def Crest (K : ℕ) (P : Pattern) :=
  ¬Summable fun i : ℕ => (((i+1:ℕ):ℝ)^(1/(K:ℝ)))*((sites P i).card:ℝ)/2^i

variable {J R K : ℕ} {P P' : Pattern}

theorem Thick.crest (t : Thick (dial R J K) P) (hr : 2 ≤ R) (hk : 0 < K) :
    Crest K P := by
  intro he
  apply t
  apply (he.mul_left (R:ℝ)).of_nonneg_of_le (fun _ => by positivity)
  intro i
  have hh : (dial R J K i:ℝ) ≤ R*((i+1:ℕ):ℝ)^(1/(K:ℝ)) := by
    apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
    rw [mul_pow,←Real.rpow_mul_natCast (by positivity),
      div_mul_cancel₀ _ (by positivity),Real.rpow_one]
    exact_mod_cast dial_bound hr hk i
  rw [Nat.cast_mul,←mul_div_assoc,←mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)

theorem Crest.mono (t : Crest K P) (he : ∀ i, (sites P i).card ≤ (sites P' i).card) :
    Crest K P' := by
  intro h;apply t
  apply h.of_nonneg_of_le (fun _ => by positivity)
  intro i
  have := he i
  gcongr

/-- At arbitrarily late levels the fraction of different residues
exceeds M/(j+1)^(1+1/K), expressed without real exponentiation. -/
theorem Crest.many (t : Crest (2*K) P) (hk : 0 < K) (M I : ℕ) :
    ∃ j : ℕ, I ≤ j ∧ (M*2^j)^K < (j+1)^(K+1)*(sites P j).card^K := by
  by_contra! h
  let e := 1/(2*(K:ℝ))
  have he : 0 < e := by unfold e;positivity
  have hg := Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1+e)
  apply t
  apply (summable_nat_add_iff I).mp
  apply (((summable_nat_add_iff (1+I)).mpr hg).mul_left (M:ℝ)).of_nonneg_of_le
    (fun _ => by positivity)
  intro i
  let j := i+I
  have hh := h j (by unfold j;omega)
  have he' : (1/(2*K:ℕ):ℝ)=e := by simp [e]
  rw [he',show i+(1+I)=j+1 by unfold j;omega,mul_one_div]
  let X := ((j+1:ℕ):ℝ)
  have hx : 0 < X := by unfold X;positivity
  change X^e*((sites P j).card:ℝ)/2^j ≤ (M:ℝ)/X^(1+e)
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,
    ←Real.rpow_add hx]
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  rw [mul_pow,←Real.rpow_mul_natCast hx.le]
  have hv : (e+(1+e))*(K:ℝ)=(↑(K+1:ℕ):ℝ) := by
    unfold e;push_cast;field_simp;ring
  rw [hv,Real.rpow_natCast]
  unfold X
  exact_mod_cast hh

end Erdos195.Shoal
