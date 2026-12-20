import Erdos195.TideSplit

/-! # From a row charge to a bound on the loss of density in one octave -/

namespace Erdos195.Tide
open Outward

variable {p : Ranking} {X S C a r n T : ℕ}

def RowBound (p : Ranking) (T X S C : ℕ) := ∀ a : ℕ,
  S ∣ a → 2*X ≤ a → a+2*S ≤ 8*X →
    mass p T a S ≤ mass p T (a+S) S + C

namespace RowBound

theorem strip (b : RowBound p T X S C) (ha : S ∣ a)
    (hl : 2*X ≤ a) (hu : a+S+r*S ≤ 8*X) :
    mass p T a (r*S) ≤ mass p T (a+S) (r*S) + r*C := by
  induction r with
  | zero => simp [mass]
  | succ r ih =>
    rw [Nat.succ_mul] at hu ⊢
    rw [Nat.succ_mul,mass_add,mass_add _ _ (a+S),show a+S+r*S = a+r*S+S by omega]
    have := ih (by omega)
    have := b (a+r*S) (dvd_add ha (dvd_mul_left _ _)) (by omega) (by omega)
    omega

theorem iterate (b : RowBound p T X S C) (ha : S ∣ a)
    (hl : 2*X ≤ a) (hu : a+n*S+r*S ≤ 8*X) :
    mass p T a (r*S) ≤ mass p T (a+n*S) (r*S) + n*(r*C) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul] at hu
    rw [Nat.succ_mul,Nat.succ_mul,← add_assoc a (n*S) S]
    have := ih (by omega)
    have := b.strip (r := r) (dvd_add ha (dvd_mul_left S n)) (by omega) (by omega)
    omega

theorem octave (b : RowBound p T X S C) (h : X = 262144*S) :
    2*mass p T (2*X) (2*X) ≤ mass p T (4*X) (4*X) + 824633720832*C := by
  have hd : S ∣ (2*X) := by rw [h]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have h₁ := b.iterate (r := 524288) (n := 524288) hd le_rfl (by omega)
  have h₂ := b.iterate (r := 524288) (n := 1048576) hd le_rfl (by omega)
  rw [show 2*X+524288*S = 4*X by omega,show 524288*S=2*X by omega] at h₁
  rw [show 2*X+1048576*S = 6*X by omega,show 524288*S=2*X by omega] at h₂
  have he := mass_add p T (4*X) (2*X) (2*X)
  rw [show 2*X+2*X = 4*X by omega,show 4*X+2*X = 6*X by omega] at he
  omega

end RowBound

def octave (p : Ranking) (X : ℕ) : Board := ⟨p,X,9*X⟩

variable {ok : Board → Prop} {fee : Board → ℕ → ℕ}

/-- The shift is always a fixed proportion of the octave. Branching
may stop early, leaving rows of size `2^r` at the bottom. -/
theorem Rule.octave (D : Rule ok fee) (hw : ok (Tide.octave p X))
    (T m r u : ℕ) (hr : r+1 ≤ 2^u) (h : X = 262144*2^(m+r)) :
    2*mass p T (2*X) (2*X) ≤ mass p T (4*X) (4*X)
      + 824633720832*((1+fee (Tide.octave p X) (m+u))*2^r) := by
  refine RowBound.octave ?_ h
  rintro a ⟨q,hq⟩ hl hu
  rw [mul_comm] at hq
  subst a
  exact (flow p T _ _).trans (Nat.add_le_add_left (D.row hw T q m r u hr
    (by simp only [Fit,Tide.octave]; omega)) _)

end Erdos195.Tide
