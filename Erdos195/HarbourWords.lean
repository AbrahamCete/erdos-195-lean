import Erdos195.HarbourCost

/-!
# An entire residue class of successors to an arbitrary word

Inactive levels are adjusted only for the word-construction argument;
the actual comparison is made in the original binary order.
-/

namespace Erdos195.Harbour

open Sieve Ray
open scoped Classical

variable {D : Set ℕ} {e : Preference} {x y c b : ℤ} {k t j : ℕ}

theorem label_copy {e' : Preference} (he : ∀ i ∈ D, e i = e' i) (x : ℤ) (t : ℕ) :
    label D e x t = label D e' x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [label,label,ih]
    by_cases h : t ∈ D
    · simp [key,he t h]
    · simp [h]

theorem translate (s : Split k x y) (hk : k < t) (m : ℤ) :
    Split k x (2^t*m+y) := by
  obtain ⟨q,hq,he⟩ := Split.signed_iff.mp s
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hk
  apply Split.signed_iff.mpr
  refine ⟨2*(2^l*m)+q,by omega,?_⟩
  rw [add_sub_assoc,he,hl,pow_add,pow_succ]
  ring

theorem successors (c : ℤ) (hj : label D e c t < j) (hu : j < 2^(mask D t).card) :
    ∃ (k : ℕ) (r : ℤ), k ∈ D ∧ k < t ∧ ∀ m : ℤ,
      Split k c (2^t*m+r) ∧ code e c < code e (2^t*m+r) ∧ label D e (2^t*m+r) t = j := by
  let e' : Preference := fun i => if i ∈ D then e i else fun _ => c/2^i
  have he (i) (hi : i ∈ D) : e' i = e i := by simp [e',hi]
  have hc : Fixed D e' t c := by
    intro i _ hi
    simp [e',key,hi]
  obtain ⟨r,_,_,hr,hl⟩ := word D e' t j hu
  rw [← label_copy he,← hl] at hj
  obtain ⟨k,hk,s,_⟩ := hc.compare hr hj
  have ht : k < t := lt_of_not_ge fun h => (ne_of_lt hj) (tied s h)
  refine ⟨k,r,hk,ht,?_⟩
  intro m
  have h₀ : ∀ i < t, key e' (2^t*m+r) i = key e' r i :=
    fun i hi => key_below e' hi r m
  have h₁ := label_eq (D := D) h₀
  have s' := translate s ht m
  refine ⟨s',?_,(label_copy he _ _).symm.trans (h₁.trans hl)⟩
  apply (s'.congr (he k hk)).mp
  exact (code_cases s'.ne e').resolve_right (fun ho =>
    lt_asymm hj (h₁ ▸ label_strict s'.symm hk ho ht))

/-- The immediate next compressed label occupies a whole progression
inside any interval of length 2^t, with a single active split. -/
theorem train {l : ℕ} (hl : l ≤ t) (c B : ℤ)
    (hu : label D e c l + 1 < 2^(mask D l).card) :
    ∃ (k : ℕ) (b : ℤ), k ∈ D ∧ k < l ∧ ∀ j : ℕ, j < 2^(t-l) →
      let z := b+2^l*j
      B < z ∧ z ≤ B+2^t ∧ Split k c z ∧ code e c < code e z ∧
        label D e z l = label D e c l + 1 := by
  obtain ⟨k,r,hk,ht,h⟩ := successors c (Nat.lt_succ_self _) hu
  let m := (B-r)/2^l+1
  let b := 2^l*m+r
  have h₀ : B < b ∧ b ≤ B+2^l := by
    have hh := Int.emod_add_mul_ediv (B-r) (2^l)
    have h₁ := Int.emod_nonneg (B-r) (show (2:ℤ)^l ≠ 0 by positivity)
    have h₂ := Int.emod_lt_of_pos (B-r) (show (0:ℤ) < 2^l by positivity)
    unfold b m
    rw [mul_add,mul_one]
    omega
  refine ⟨k,b,hk,ht,?_⟩
  intro j hj
  have hj' : (j:ℤ)+1 ≤ 2^(t-l) := by exact_mod_cast hj
  have h₁ := mul_le_mul_of_nonneg_left hj' (show (0:ℤ) ≤ 2^l by positivity)
  rw [mul_add,mul_one,← pow_add,Nat.add_sub_of_le hl] at h₁
  have h₂ : (0:ℤ) ≤ 2^l*j := by positivity
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  rw [show b+2^l*j = 2^l*(m+j)+r by unfold b; ring]
  exact h _

end Erdos195.Harbour
