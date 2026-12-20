import Erdos195.Five

/-!
# Canonical Erdős 195 bounds and equivalent remaining alternatives

We use the exact supremum in the Formal Conjectures question throughout.
The variant statements are the two known bounds, not a purported answer.
-/

namespace Erdos195

private theorem universal_le_four {k : ℕ} (h : ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k) :
    k ≤ 4 := by
  obtain ⟨f, hf⟩ := avoids_five
  exact le_of_not_gt (fun hk => hf k hk (h f))

theorem erdos_195.variants.leq_4_bound :
    4 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  exact csSup_le ⟨3, unavoidable_three⟩ (fun _ hk => universal_le_four hk)

theorem erdos_195.variants.leq_5_bound :
    5 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  exact le_trans erdos_195.variants.leq_4_bound (by decide)

theorem geq_3_bound :
    3 ≤ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  exact le_csSup ⟨4, fun _ hk => universal_le_four hk⟩ unavoidable_three

theorem three_or_four :
    (3 = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}) ∨
    (4 = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}) := by
  have := erdos_195.variants.leq_4_bound
  have := geq_3_bound
  omega

theorem four_iff :
    4 = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} ↔
      ∀ f : ℕ ≃ ℤ, HasMonotoneAP f 4 := by
  constructor
  · intro h
    by_contra hn
    have hu : sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} ≤ 3 := by
      refine csSup_le ⟨3, unavoidable_three⟩ ?_
      intro k hk
      have := universal_le_four hk
      by_cases he : k = 4
      · subst k
        exact False.elim (hn hk)
      omega
    omega
  · intro h
    exact le_antisymm (le_csSup ⟨4, fun _ hk => universal_le_four hk⟩ h)
      erdos_195.variants.leq_4_bound

theorem three_iff :
    3 = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} ↔
      ∃ p : Ranking, Function.Injective p ∧ FourFree p := by
  constructor
  · intro h
    have hn : ¬ ∀ f : ℕ ≃ ℤ, HasMonotoneAP f 4 := fun hs =>
      (by decide : (3:ℕ) ≠ 4) (h.trans (four_iff.mpr hs).symm)
    obtain ⟨f, hf⟩ := not_forall.mp hn
    exact ⟨f.symm, f.symm.injective, (fourFree_iff f).mpr hf⟩
  · rintro ⟨p, hi, h⟩
    obtain ⟨f,hf⟩ := counterexample_of_rank hi h
    exact three_or_four.resolve_right (fun hs => hf (four_iff.mp hs f))

end Erdos195
