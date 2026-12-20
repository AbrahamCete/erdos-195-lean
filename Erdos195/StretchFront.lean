import Erdos195.StretchLayer

/-!
# An unrestricted initial block in an AP4-free order of the integers

Use binary order only on the quotient by the length of a period. After
k lifts every dangerous step projects to a nonconstant progression of
quotients. No restriction is needed within a single period.
-/

namespace Erdos195.Stretch

def seed (k : ℕ) (R : RelationZ) : RelationZ := fun i j =>
  code pref (i / 2^k) < code pref (j / 2^k) ∨ (i / 2^k = j / 2^k ∧ R i j)

def display (k : ℕ) (R : RelationZ) := stack k (seed k R)

variable {R : RelationZ} {k : ℕ} {i j : ℤ}

theorem seed_line (h : Line R) (k : ℕ) : Line (seed k R) where
  asymm := by
    rintro x y (h₁ | ⟨he,h₁⟩) (h₂ | ⟨hf,h₂⟩)
    · exact lt_asymm h₁ h₂
    · rw [hf] at h₁
      exact lt_irrefl _ h₁
    · rw [he] at h₂
      exact lt_irrefl _ h₂
    · exact h.asymm h₁ h₂
  trans := by
    rintro x y z (h₁ | ⟨he,h₁⟩) (h₂ | ⟨hf,h₂⟩)
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inl (hf ▸ h₁)
    · exact Or.inl (he.symm ▸ h₂)
    · exact Or.inr ⟨he.trans hf,h.trans h₁ h₂⟩
  total := by
    intro x y hn
    by_cases he : x / 2^k = y / 2^k
    · exact (h.total hn).imp (fun h₁ => Or.inr ⟨he,h₁⟩) (fun h₂ => Or.inr ⟨he.symm,h₂⟩)
    · exact (lt_or_gt_of_ne ((code_injective pref).ne he)).imp Or.inl Or.inl

theorem seed_safe (h : Line R) (k : ℕ) : Safe k (seed k R) := by
  rintro x y ⟨u,hu⟩ ha hb _
  have hn : x ≠ y := fun he => (seed_line h k).asymm ha (he ▸ ha)
  have hn' : u ≠ 0 := by intro he; rw [he,mul_zero] at hu; omega
  have he : y = x + 2^k*u := by omega
  have hd : y/2^k = x/2^k + u := by rw [he, Int.add_mul_ediv_left _ _ (by positivity)]
  have he' : (2*y-x)/2^k = 2*(y/2^k)-x/2^k := by
    rw [show 2*y-x = y+2^k*u by omega, Int.add_mul_ediv_left _ _ (by positivity)]
    omega
  have h₁ := ha.resolve_right (fun hc => hn' (by have := hc.1; omega))
  have h₂ := hb.resolve_right (fun hc => hn' (by have := hc.1; omega))
  rw [he'] at h₂
  exact binary_no_three h₁ h₂

theorem first_quotient {a : ℤ} (ha : a ≠ 0) : code pref 0 < code pref a := by
  apply (lt_or_gt_of_ne ((code_injective pref).ne ha.symm)).resolve_right
  rintro ⟨t,_,ht⟩
  change key pref a t < key pref 0 t at ht
  rw [show key pref 0 t = false by simp [key,pref]] at ht
  revert ht
  cases key pref a t <;> decide

theorem compare (k : ℕ) (R : RelationZ) (i j : ℤ) :
    display k R (spread k i) (spread k j) ↔ seed k R i j :=
  in_stack _ _ _ _

theorem within {k : ℕ} (R : RelationZ) (he : i / 2^k = j / 2^k) :
    display k R (spread k i) (spread k j) ↔ R i j := by
  rw [compare,seed,he]
  exact ⟨fun h => (h.resolve_left (lt_irrefl _)).2, fun h => Or.inr ⟨rfl,h⟩⟩

/-- Every length-`2^k` period of surviving indices can be ordered
independently. The period starting at zero comes first. -/
theorem universal (h : Line R) (k : ℕ) :
    Line (display k R) ∧ Safe 0 (display k R) ∧
    (∀ i j : ℤ, i / 2^k = j / 2^k →
      (display k R (spread k i) (spread k j) ↔ R i j)) ∧
    ∀ i : ℤ, 0 ≤ i → i < 2^k → ∀ x : ℤ,
      (∀ j : ℤ, 0 ≤ j → j < 2^k → spread k j ≠ x) → display k R (spread k i) x := by
  refine ⟨stack_line (seed_line h k) k,
    stack_safe k 0 (by rw [zero_add]; exact seed_safe h k),
    fun _ _ he => within R he, ?_⟩
  intro i hi hu x hx
  by_cases hs : ∃ j, spread k j = x
  · obtain ⟨j,rfl⟩ := hs
    have hn : j/2^k ≠ 0 := by
      intro he
      have he' := Int.emod_add_mul_ediv j (2^k)
      rw [he,mul_zero,add_zero] at he'
      have hl := Int.emod_nonneg j (show (2:ℤ)^k ≠ 0 by positivity)
      have hr := Int.emod_lt_of_pos j (show (0:ℤ) < 2^k by positivity)
      exact hx j (by omega) (by omega) rfl
    rw [compare]
    left
    rw [Int.ediv_eq_zero_of_lt hi hu]
    exact first_quotient hn
  · exact lead _ _ _ _ (not_exists.mp hs)

end Erdos195.Stretch
