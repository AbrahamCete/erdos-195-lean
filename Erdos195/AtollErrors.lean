import Erdos195.AtollBlocks

/-! # Counting the wrong predictions on a low-bit prefix -/

namespace Erdos195.Atoll
open Reef

namespace Script
open scoped Classical

variable (s : Script) {x y : ℤ} {i j : ℕ}

noncomputable def errors : ℕ → ℤ → ℕ
  | 0, _ => 0
  | i+1, x => errors i x + if s.ok i x then 0 else 1

theorem step (i : ℕ) (x : ℤ) :
    s.errors (i+1) x = s.errors i x + if s.ok i x then 0 else 1 := rfl

theorem same (h : (2:ℤ)^j ∣ x-y) : s.errors j x = s.errors j y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [errors,errors,s.localize h,ih ((pow_dvd_pow _ (Nat.le_succ j)).trans h)]

theorem stretch (x : ℤ) (h : i ≤ j) :
    s.errors i x ≤ s.errors j x ∧ s.errors j x+i ≤ s.errors i x+j := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ j _ ih =>
    rw [s.step j]
    split <;> constructor <;> omega

theorem exactOn (h : i ≤ j) (hw : ∀ b, i ≤ b → b < j → s.ok b x) :
    s.errors j x = s.errors i x := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [errors,ite_eq_left (hw _ hj (by omega)),add_zero]
    exact ih fun b hb hu => hw b hb (by omega)

theorem pull_errors {k : ℕ} {r d : ℤ} (hd : Odd d) (y : ℤ) (i : ℕ) :
    s.errors (k+i) (r+d*2^k*y) = s.errors k r + (s.pull k r d hd).errors i y := by
  induction i with
  | zero =>
    rw [Nat.add_zero,errors,Nat.add_zero]
    exact s.same ⟨d*y,by ring⟩
  | succ i ih =>
    rw [←Nat.add_assoc,errors,step _ i,ih,Nat.add_assoc]
    rfl

theorem agree (h : (2:ℤ)^j ∣ x-y) (hi : i ≤ j) : s.errors i x = s.errors i y :=
  s.same ((pow_dvd_pow _ hi).trans h)

end Script

end Erdos195.Atoll
