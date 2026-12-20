import Erdos195.HarbourWords

/-!
# An arbitrarily narrow rational slot for the ratio of the middle terms

Use m < 2r and r+2 ≤ m, so the open slot (r/m,(r+1)/m) is
strictly inside (1/2,1). Each substep leaves room for a complete word.
-/

namespace Erdos195.Harbour

open Sieve Ray

structure Angle where
  m : ℕ
  r : ℕ
  low : m < 2*r
  high : r+2 ≤ m

def Angle.width (A : Angle) := 4*A.m
def Angle.Fits (A : Angle) (b c : ℤ) := A.r*c < A.m*b ∧ A.m*b < (A.r+1:ℤ)*c
def Angle.base (A : Angle) (c : ℤ) := (A.r*c)/(A.m:ℤ)

variable {c b : ℤ} {V p t : ℕ}

theorem Angle.pos (A : Angle) : 0 < A.m := by have := A.high; omega

theorem Angle.geometry (A : Angle) (hp : A.width ≤ p) (hV : V ≤ 2^t)
    (hc : (p:ℤ)*2^t < c) (hu : c ≤ (p+1:ℤ)*2^t)
    (hl : A.base c < b) (hh : b ≤ A.base c+2^t) :
    V < 2*b-c ∧ 2*b-c < b ∧ b < c ∧ b ≤ (p:ℤ)*2^t ∧ A.Fits b c := by
  have hh₀ : (0:ℤ) < 2^t := by positivity
  have hm : (0:ℤ) < A.m := by exact_mod_cast A.pos
  have hm' : (A.m:ℤ) ≤ p := by
    exact_mod_cast (show A.m ≤ p by unfold width at hp; omega)
  have hc' : (A.m:ℤ)*2^t < c := (mul_le_mul_of_nonneg_right hm' hh₀.le).trans_lt hc
  have hc₀ : 0 < c := lt_trans (by positivity) hc'
  have he := Int.emod_add_mul_ediv (A.r*c) (A.m:ℤ)
  have h₀ := Int.emod_nonneg (A.r*c) hm.ne'
  have h₁ := Int.emod_lt_of_pos (A.r*c) hm
  have hb₀ := mul_le_mul_of_nonneg_left (show A.base c+1 ≤ b by omega) hm.le
  have hb₁ := mul_le_mul_of_nonneg_left hh hm.le
  unfold base at hb₀ hb₁
  rw [mul_add,mul_one] at hb₀
  rw [mul_add] at hb₁
  have hlo : (A.r:ℤ)*c < A.m*b := by omega
  have hhi : (A.m:ℤ)*b < (A.r+1:ℤ)*c := by rw [add_mul,one_mul]; omega
  have h₂ : (A.m:ℤ)+1 ≤ 2*A.r := by exact_mod_cast A.low
  have h₃ : (A.r:ℤ)+2 ≤ A.m := by exact_mod_cast A.high
  have hv : (V:ℤ) ≤ 2^t := by exact_mod_cast hV
  have ha : V < 2*b-c := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith [mul_le_mul_of_nonneg_right h₂ hc₀.le,mul_le_mul_of_nonneg_left hv hm.le]
  have hb : b+2^t < c := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith [mul_le_mul_of_nonneg_right h₃ hc₀.le]
  rw [add_mul,one_mul] at hu
  exact ⟨ha,by omega,by omega,by omega,hlo,hhi⟩

/-- A leak asks only for the reflection of a pair already in the support,
and only in the designated slot. It does not demand any fourth point. -/
structure Leak (A : Angle) (V : ℕ) (D : Set ℕ) (e : Preference) (F : Set ℤ)
    (k : ℕ) (b c : ℤ) : Prop where
  large : V < 2*b-c
  first : 2*b-c < b
  next : b < c
  slot : A.Fits b c
  left : 2*b-c ∈ F
  right : b ∈ F
  absent : c ∉ F
  active : k ∈ D
  split : Split k c b
  order : code e c < code e b

/-- A long arithmetic progression of second terms at a single third
term, with one common active split. -/
def Burst (A : Angle) (V C : ℕ) (D : Set ℕ) (u : ℕ → ℕ) (e : Preference) (F : Set ℤ) :=
  ∃ (c b : ℤ) (k l n : ℕ), V < c ∧ k < l ∧ l ≤ u c.natAbs.log2 ∧
    C*c.natAbs < n*2^u c.natAbs.log2 ∧
    ∀ j : ℕ, j < n → Leak A V D e F k (b+2^l*j) c

end Erdos195.Harbour
