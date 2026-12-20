import Erdos195.ChordRange
import Erdos195.OutwardBlock

/-!
# Transport on strips tested only for short monotone triples

A row has D columns, but the jump per round is a full 1/512 of X.
Only the number of short strides tested, not the length of the jump,
enters the price per row.
-/

namespace Erdos195.Short

open Chord Outward

def Gap (p : Ranking) (X W : ℕ) :=
  ∀ a t : ℤ, (X:ℤ) ≤ a → 0 < t → Dyadic t → a+2*t ≤ 10*X → 2*t < W →
    ¬ ((p a < p (a+t) ∧ p (a+t) < p (a+2*t)) ∨
       (p (a+2*t) < p (a+t) ∧ p (a+t) < p a))

variable {p : Ranking} {X W k m D a S : ℕ}

theorem flat (hp : Function.Injective p) (g : Gap p X W)
    (hw : W ≤ X) (hc : 1024*(k+1)*D ≤ W) (hd : 0 < D) :
    Flat p X (9*X) (4*D*(k+1)) := by
  intro x t hx ht hdy hu
  rcases hx with ⟨hl,hr⟩
  have hh : 1024*((k:ℤ)+1)*D ≤ W := by exact_mod_cast hc
  have h' : (0:ℤ) < D := by omega
  have h₀ : 2*t < W := by linarith
  have h₁ := g x t hl ht hdy (by omega) h₀
  have h₂ : p x ≠ p (x+t) := hp.ne (by omega)
  have h₃ : p (x+t) ≠ p (x+2*t) := hp.ne (by omega)
  unfold Fast
  rw [show x+t+t = x+2*t by omega]
  omega

def Empty (p : Ranking) (X W : ℕ) :=
  Gap p X W ∧ Guard p X (9*X) W

structure Block (p : Ranking) (X k D m S : ℕ) : Prop where
  inj : Function.Injective p
  free : Guard p X (9*X) (4*D*(k+1))
  base : X = 2^k
  test : Flat p X (9*X) (4*D*(k+1))
  dyadic : D = 2^m
  step : X = 512*S
  sub : D ≤ S
  divides : D ∣ S

namespace Block

variable (b : Block p X k D m S)
include b

theorem row (hl : 2*X ≤ a) (hu : a+S+D ≤ 8*X) (T : ℕ) :
    mass p T a D ≤ mass p T (a+S) D + 1 := by
  apply mass_row b.inj (by rw [b.dyadic]; positivity)
  intro i j hi hj hr
  have hi' : i ≠ j := by rintro rfl; omega
  have hv : (D:ℤ) ∣ (↑(a+S+j:ℕ):ℤ)-↑(a+j:ℕ) := by
    rw [show (↑(a+S+j:ℕ):ℤ)-↑(a+j:ℕ) = S by omega]
    exact_mod_cast b.divides
  have := b.step
  have := b.sub
  have hh : p (↑(a+i)) < p (↑(a+j)) ↔ p (↑(a+i)) < p (↑(a+S+j)) :=
    Chord.move (D := D) (k := k) (m := m) b.inj b.free
      (by exact_mod_cast b.base) b.test (by exact_mod_cast b.dyadic)
      ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
      (by rw [abs_lt]; omega) hv
      (by rw [abs_eq_max_neg]; omega) (by rw [abs_eq_max_neg]; omega) (by omega)
  have he : p (↑(a+i)) ≠ p (↑(a+S+j)) := b.inj.ne (by omega)
  omega

theorem strip {r : ℕ} (hl : 2*X ≤ a) (hu : a+S+r*D ≤ 8*X) (T : ℕ) :
    mass p T a (r*D) ≤ mass p T (a+S) (r*D) + r := by
  induction r with
  | zero => simp [mass]
  | succ r ih =>
    rw [Nat.succ_mul] at hu ⊢
    rw [mass_add,mass_add _ _ (a+S),show a+S+r*D = a+r*D+S by omega]
    have := ih (by omega)
    have := b.row (a := a+r*D) (by omega) (by omega) T
    omega

theorem iterate {r n : ℕ} (hl : 2*X ≤ a) (hu : a+n*S+r*D ≤ 8*X) (T : ℕ) :
    mass p T a (r*D) ≤ mass p T (a+n*S) (r*D) + n*r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul] at hu
    rw [Nat.succ_mul,Nat.succ_mul,← add_assoc a (n*S) S]
    have := ih (by omega)
    have := b.strip (a := a+n*S) (r := r) (by omega) (by omega) T
    omega

theorem octave {r : ℕ} (hr : r*D = 2*X) (T : ℕ) :
    2*mass p T (2*X) (2*X) ≤ mass p T (4*X) (4*X) + 3072*r := by
  have := b.step
  have h₁ := b.iterate (a := 2*X) (r := r) (n := 1024) le_rfl (by omega) T
  have h₂ := b.iterate (a := 2*X) (r := r) (n := 2048) le_rfl (by omega) T
  rw [hr,show 2*X+1024*S = 4*X by omega] at h₁
  rw [hr,show 2*X+2048*S = 6*X by omega] at h₂
  have he := mass_add p T (4*X) (2*X) (2*X)
  rw [show 2*X+2*X = 4*X by omega,show 4*X+2*X = 6*X by omega] at he
  omega

end Block

end Erdos195.Short
