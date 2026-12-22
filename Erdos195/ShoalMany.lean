import Erdos195.ShoalBand

/-! # Explicit large sets of distinct lanes at a single power-saving step -/

namespace Erdos195.Shoal

variable {c d m : ℕ} {P : Pattern} {p : Ranking} {r D z : ℤ}

theorem Wide.many (t : Wide c d m P) (hc : 0 < c) (hm : 2 ≤ m) (M I : ℕ) :
    ∃ j : ℕ, I ≤ j ∧ M^(m*c)*2^(j*mark c d m) < ((j+1)^2*(sites P j).card)^(m*c) := by
  by_contra! h
  have hg := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))
  apply t
  apply (summable_nat_add_iff I).mp
  apply (((summable_nat_add_iff (1+I)).mpr hg).mul_left (M:ℝ)).of_nonneg_of_le
    (fun _ => by positivity)
  intro i
  let j := i+I
  have hh := h j (by unfold j;omega)
  rw [show i+(1+I)=j+1 by unfold j;omega,mul_one_div,div_le_div_iff₀
    (by positivity) (by positivity),mul_comm ((sites P j).card:ℝ)]
  apply le_of_pow_le_pow_left₀ (by positivity : m*c ≠ 0) (by positivity)
  rw [mul_pow (M:ℝ),←Real.rpow_mul_natCast (by positivity),
    div_mul_cancel₀ _ (by positivity),Real.rpow_natCast,←pow_mul]
  exact_mod_cast hh

theorem Broad.many (t : Broad p c d m r D z) (hc : 0 < c) (hm : 2 ≤ m)
    (L N M I : ℕ) :
    ∃ j : ℕ, I ≤ j ∧ M^(m*c)*2^(j*mark c d m) <
      ((j+1)^2*(sites (band p c d r D z L N) j).card)^(m*c) :=
  (t L N).many hc hm M I

theorem power_permutation (c d m : ℕ) (hd : d < c) (hm : 2 ≤ m) :
    ∃ C : ℤ, 0 < C ∧ ∀ f : ℕ ≃ ℤ, HasMonotoneAP f 4 ∨ ∀ r D : ℤ, 0 < D →
      ∃ (z a : ℤ) (i : ℕ), |z| ≤ C ∧ z%2 = 1 ∧ D ∣ a-r ∧
        Gulf f.symm c d m a (D*2^i) z := by
  obtain ⟨C,hC,h⟩ := powers c d m hd hm
  exact ⟨C,hC,fun f => or_iff_not_imp_left.mpr fun h4 r D hD =>
    (h f.symm f.symm.injective ((fourFree_iff f).mpr h4) r D hD).2⟩

end Erdos195.Shoal
