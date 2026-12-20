import Erdos195.SieveMass

/-!
# Realising compressed words at a prescribed height

Use the preferred bit at inactive levels. Within this section of the
binary tree, unequal compressed prefixes necessarily split at an active
level, even when the original preferences depend on the whole residue.
-/

namespace Erdos195.Sieve

open Ray
open scoped Classical

def Fixed (D : Set ℕ) (e : Preference) (t : ℕ) (x : ℤ) :=
  ∀ i < t, i ∉ D → key e x i = false

variable {D : Set ℕ} {e : Preference} {t u j : ℕ} {x y : ℤ}

theorem Fixed.short (h : Fixed D e t x) (hu : u ≤ t) : Fixed D e u x :=
  fun i hi => h i (hi.trans_le hu)

theorem Fixed.compare (hx : Fixed D e t x) (hy : Fixed D e t y)
    (h : label D e x t < label D e y t) :
    ∃ k ∈ D, Split k x y ∧ code e x < code e y := by
  obtain ⟨k,s⟩ := split_exists (show x ≠ y by rintro rfl; omega)
  have hk : k < t := by
    by_contra! hh
    apply (ne_of_lt h)
    apply label_eq
    intro i hi
    obtain ⟨r,a,b,_,_,_,rfl,rfl⟩ := s
    exact (key_below e (hi.trans_le hh) r a).trans (key_below e (hi.trans_le hh) r b).symm
  have hd : k ∈ D := by
    by_contra hn
    have hu := (hx k hk hn).trans (hy k hk hn).symm
    obtain ⟨r,a,b,_,_,hp,rfl,rfl⟩ := s
    rw [key_at,key_at,decide_eq_decide] at hu
    have := bit_cases e k r
    omega
  exact ⟨k,hd,s,(code_cases s.ne e).resolve_right (fun ho =>
    lt_asymm h (label_strict s.symm hd ho hk))⟩

theorem word (D : Set ℕ) (e : Preference) (t j : ℕ) (hj : j < 2^(mask D t).card) :
    ∃ x : ℤ, 0 ≤ x ∧ x < 2^t ∧ Fixed D e t x ∧ label D e x t = j := by
  induction t generalizing j with
  | zero =>
    simp [mask] at hj
    exact ⟨0,le_rfl,by simp,fun _ h => False.elim (Nat.not_lt_zero _ h),by simp [label,hj]⟩
  | succ t ih =>
    let p := if t ∈ D then j / 2 else j
    have hh : p < 2^(mask D t).card := by
      rw [mask_step] at hj
      unfold p
      split_ifs at * <;> first | exact hj | (rw [pow_succ] at hj; omega)
    obtain ⟨r,hr,hr',hf,hl⟩ := ih p hh
    let d := if t ∈ D ∧ j%2 = 1 then 1-bit e t r else bit e t r
    have hd : d = 0 ∨ d = 1 := by
      have := bit_cases e t r
      unfold d
      split <;> omega
    let x := 2^t*d+r
    have hx : x = r ∨ x = 2^t+r := by rcases hd with h | h <;> simp [x,h]
    have h₀ : ∀ i < t, key e x i = key e r i := fun _ hi => key_below e hi r d
    have h₁ : key e x t = decide (t ∈ D ∧ j%2 = 1) := by
      unfold x
      rw [key_at,decide_eq_decide]
      unfold d
      have := bit_cases e t r
      by_cases h : t ∈ D ∧ j%2 = 1 <;> simp [h] <;> omega
    refine ⟨x,by omega,by rw [pow_succ]; omega,?_,?_⟩
    · intro i hi hu
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ht | rfl
      · exact (h₀ i ht).trans (hf i ht hu)
      · simp [h₁,hu]
    · rw [label,label_eq (D := D) h₀,hl,h₁]
      unfold p
      by_cases h : t ∈ D
      · simp only [h,↓reduceIte,true_and,decide_eq_true_eq]
        split <;> omega
      · simp [h]

/-- All compressed values occur in every complete 2^t block. -/
theorem lift_word (D : Set ℕ) (e : Preference) (t j : ℕ) (hj : j < 2^(mask D t).card)
    (m : ℤ) : ∃ x : ℤ, m*2^t ≤ x ∧ x < (m+1)*2^t ∧
      Fixed D e t x ∧ label D e x t = j := by
  obtain ⟨r,h₀,h₁,hf,hl⟩ := word D e t j hj
  have he : ∀ i < t, key e (2^t*m+r) i = key e r i := fun _ hi => key_below e hi r m
  exact ⟨2^t*m+r,by rw [mul_comm m]; omega,by rw [add_mul,one_mul,mul_comm m]; omega,
    fun i hi hn => (he i hi).trans (hf _ hi hn),(label_eq he).trans hl⟩

end Erdos195.Sieve
