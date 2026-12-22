import Erdos195.KiteRead

/-! # Return to actual offsets from three, without a zero-offset assumption -/

namespace Erdos195.Kite

open Erdos195.RayMerge

/-- Every gap in the specified range on the given side is forward. -/
def Open (σ : ℤ) (A : Ray) (x m : ℕ) :=
  ∀ y : ℕ, 2 ≤ σ*((y:ℤ)-3*x) → σ*((y:ℤ)-3*x) ≤ m → A x < A y

def Steady (σ : ℤ) (A : Ray) := ∃ L, ∀ x : ℕ, L ≤ x → Open σ A x 26

def Aperture (σ : ℤ) (A : Ray) (R : ℕ) (g : ℕ → ℕ) :=
  ∀ n x : ℕ, 3^n ≤ x → x ≤ R*3^n → Open σ A x (g n)

variable {A B : Ray} {σ T x e S : ℤ} {m : ℕ} {g : ℕ → ℕ}

theorem Open.move (h : Open σ A (x-σ).toNat m) (a : Side σ)
    (l : 30 ≤ x) (u : 0 ≤ e) (b : e+2 ≤ m) :
    clock σ A x < clock σ A (3*x+σ*e) := by
  apply h
  · rcases a with rfl|rfl <;> omega
  rcases a with rfl|rfl <;> omega

theorem install (a : Function.Injective A) (s : Side σ)
    (h : Steady σ A) (d : Still σ (clock σ A)) :
    ∃ L : ℤ, ∀ T : ℤ, L ≤ T → Gate σ T (clock σ A) := by
  obtain ⟨N,v⟩ := h
  obtain ⟨M,p⟩ := d
  refine ⟨max 30 (max (N+1) M),fun T t =>
    ⟨s,by omega,clock_sep a s,?_,fun w b => p w (by omega)⟩⟩
  intro x r e l u
  exact (v (x-σ).toNat (by rcases s with rfl|rfl <;> omega)).move s
    (by omega) l (by omega)

theorem Aperture.win (h : Aperture σ A (6*S+1).toNat g) (r : Side σ)
    (a : 30 ≤ T) (s : 1 ≤ S) (n : ℕ) :
    Window σ T S (3^n) (g n) (clock σ A) := by
  intro x f l z e b u
  have p : 1 ≤ (3:ℤ)^n := one_le_pow₀ (by decide)
  have c : (3:ℤ)^n ≤ ↑(x-σ).toNat := by rcases r with rfl|rfl <;> omega
  have i : (↑(x-σ).toNat:ℤ) ≤ ↑(6*S+1).toNat*3^n := by
    rw [Int.toNat_of_nonneg (show 0 ≤ 6*S+1 by omega)]
    rw [add_mul,one_mul]
    rcases r with rfl|rfl <;> omega
  exact (h n (x-σ).toNat (by exact_mod_cast c) (by exact_mod_cast i)).move r
    (by omega) b u

end Erdos195.Kite
