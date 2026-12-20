import Erdos195.Rotor
import Mathlib.Tactic.IntervalCases

/-!
# Why one cannot replace the adaptive returns by exact returns only

Reversing finitely many ternary digits works on every finite interval.
This is a non-proper comparison model, not an enumeration of the integers.
-/

namespace Erdos195.Rotor.Ternary

def code : ℕ → ℤ → ℤ
  | 0, _ => 0
  | n+1, x => x%3 * 3^n + code n (x/3)

theorem bounds (n : ℕ) (x : ℤ) : 0 ≤ code n x ∧ code n x < 3^n := by
  induction n generalizing x with
  | zero => simp [code]
  | succ n ih =>
    have h₀ : 0 ≤ x%3 := by omega
    have h₁ : x%3 ≤ 2 := by omega
    rw [code,pow_succ]
    have := ih (x/3)
    interval_cases x%3 <;> omega

theorem order (n : ℕ) (x y : ℤ) :
    code (n+1) x < code (n+1) y ↔
      x%3 < y%3 ∨ x%3 = y%3 ∧ code n (x/3) < code n (y/3) := by
  rw [code,code]
  have := bounds n (x/3)
  have := bounds n (y/3)
  have hx : 0 ≤ x%3 := by omega
  have hx' : x%3 ≤ 2 := by omega
  have hy : 0 ≤ y%3 := by omega
  have hy' : y%3 ≤ 2 := by omega
  interval_cases x%3 <;> interval_cases y%3 <;> omega

theorem equal {n : ℕ} {x y : ℤ} (e : code n x = code n y) : (3:ℤ)^n ∣ x-y := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have a := (order n x y).mpr.mt (not_lt.mpr e.ge)
    have b := (order n y x).mpr.mt (not_lt.mpr e.le)
    obtain ⟨k,hk⟩ := ih (x := x/3) (y := y/3) (by omega)
    rw [pow_succ']
    exact ⟨k,by rw [mul_assoc]; omega⟩

theorem exact_return {n : ℕ} {t s : ℤ} (h : code n s < code n t) :
    code n (3*(t-s)) < code n t := by
  induction n generalizing t s with
  | zero => simp [code] at h
  | succ n ih =>
    rw [order] at h ⊢
    by_cases ht : t%3 = 0
    · have h' := ih (t := t/3) (s := s/3) (by omega)
      exact Or.inr ⟨by omega,by rwa [show 3*(t-s)/3 = 3*(t/3-s/3) by omega]⟩
    exact Or.inl (by omega)

theorem no_four (n : ℕ) (x y : ℤ) (a : code n x < code n y)
    (b : code n y < code n (2*y-x)) (c : code n (2*y-x) < code n (3*y-2*x)) :
    False := by
  induction n generalizing x y with
  | zero => simp [code] at a
  | succ n ih =>
    rw [order] at a b c
    have e : (2*y-x)/3 = 2*(y/3)-x/3 := by omega
    have f : (3*y-2*x)/3 = 3*(y/3)-2*(x/3) := by omega
    rw [e] at b c
    rw [f] at c
    exact ih (x/3) (y/3) (by omega) (by omega) (by omega)

private theorem depth (n : ℕ) : (n:ℤ) < 3^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

/-- The error-free transfer alone is compatible with every finite
four-free test, even when required for all ordered pairs. -/
theorem finite (R : ℕ) :
    ∃ q : Ranking, Set.InjOn q (Set.Icc (-(R:ℤ)) R) ∧ FourFree q ∧
      ∀ s t : ℤ, q s < q t → q (3*(t-s)) < q t := by
  let n := 2*R
  let q := fun x => (code n x).toNat
  have eq (x) : (q x:ℤ) = code n x := Int.toNat_of_nonneg (bounds n x).1
  have cmp (x y) : q x < q y ↔ code n x < code n y := by
    rw [← eq,← eq]; omega
  refine ⟨q,?_,fun a b e f g => no_four n a b ((cmp _ _).mp e)
    ((cmp _ _).mp f) ((cmp _ _).mp g),fun s t h =>
      (cmp _ _).mpr (exact_return ((cmp _ _).mp h))⟩
  intro x hx y hy hxy
  change -(R:ℤ) ≤ x ∧ x ≤ R at hx
  change -(R:ℤ) ≤ y ∧ y ≤ R at hy
  obtain ⟨k,hk⟩ := equal (n := n) (x := x) (y := y) (by rw [← eq,← eq,hxy])
  have ht := depth n
  have hm : (n:ℤ) = 2*R := by unfold n; push_cast; rfl
  rcases lt_trichotomy k 0 with l | l | l
  · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ (3:ℤ)^n by omega)
    omega
  · rw [l,mul_zero] at hk; omega
  have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ (3:ℤ)^n by omega)
  omega

end Erdos195.Rotor.Ternary
