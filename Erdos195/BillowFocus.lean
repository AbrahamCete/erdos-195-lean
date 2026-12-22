import Erdos195.OutwardSeries

/-!
# The same position sees old-to-new mass loss at every resolution

Bisect two adjacent rows. The difference of their masses is a positive
combination of three adjacent half-row differences, with coefficients
1, 2, 1. Follow a large difference all the way to a single site.
-/

namespace Erdos195.Billow

open Outward

variable {p : Ranking} {T a L C : ℕ}

/-- The drop in mass exceeds the row length divided by the price. -/
def Falls (p : Ranking) (T a L C : ℕ) :=
  L + C * mass p T (a+L) L < C * mass p T a L

theorem Falls.split (h : Falls p T a (2*L) C) :
    ∃ b, a ≤ b ∧ b+2*L ≤ a+2*(2*L) ∧ Falls p T b L (2*C) := by
  by_contra! no
  have e := no a le_rfl (by omega)
  have f := no (a+L) (by omega) (by omega)
  have g := no (a+L+L) (by omega) (by omega)
  unfold Falls at *
  rw [two_mul, ← Nat.add_assoc, mass_add, mass_add] at h
  simp only [not_lt] at e f g
  linarith only [e,f,g,h]

/-- Every larger ancestor row pair contains the chosen site. -/
theorem Falls.focus {k : ℕ} (h : Falls p T a (2^k) C) :
    ∃ z, a ≤ z ∧ z < a+2*2^k ∧ ∀ j l : ℕ, j+l = k →
      ∃ b, a ≤ b ∧ b+2*2^l ≤ a+2*2^k ∧ b ≤ z ∧ z < b+2*2^l ∧
        Falls p T b (2^l) (C * 2^j) := by
  induction k generalizing a C with
  | zero =>
    refine ⟨a,le_rfl,by omega,?_⟩
    rintro j l e
    obtain rfl : j = 0 := by omega
    obtain rfl : l = 0 := by omega
    exact ⟨a,le_rfl,le_rfl,le_rfl,by omega,by simpa using h⟩
  | succ k ih =>
    rw [pow_succ'] at h ⊢
    obtain ⟨b,ab,be,f⟩ := h.split
    obtain ⟨z,bz,ze,good⟩ := ih f
    refine ⟨z,le_trans ab bz,lt_of_lt_of_le ze be,?_⟩
    rintro (_|j) l e
    · have el : l = k+1 := by omega
      subst l
      rw [pow_succ']
      exact ⟨a,le_rfl,le_rfl,le_trans ab bz,lt_of_lt_of_le ze be,by simpa using h⟩
    · obtain ⟨c,bc,ce,cz,zc,hc⟩ := good j l (by omega)
      refine ⟨c,le_trans ab bc,le_trans ce be,cz,zc,?_⟩
      rw [pow_succ', show C*(2*2^j) = 2*C*2^j by ring]
      exact hc


/-- The window, the threshold, and the focus are fixed before the scale. -/
def Dip (p : Ranking) (T X B z : ℕ) :=
  2*X ≤ z ∧ z < 8*X ∧ ∀ j l : ℕ, 2^j * 2^l = X →
    ∃ a, 2*X ≤ a ∧ a+2*2^l ≤ 8*X ∧ a ≤ z ∧ z < a+2*2^l ∧
      Falls p T a (2^l) (4*2^j*B)

private theorem initial {X B : ℕ} (hx : 0 < X) (hb : 0 < B)
    (h : density p T (2*X) + 1/(B:ℝ) < density p T X) :
    ∃ a, 2*X ≤ a ∧ a+2*(2*X) ≤ 8*X ∧ Falls p T a (2*X) (2*B) := by
  unfold density at h
  rw [show 2*(2*X) = 4*X by omega, show 4*X = 2*X+2*X by omega,
    mass_add, show 2*X+2*X = 4*X by omega, show 4*X+2*X = 6*X by omega] at h
  push_cast at h
  field_simp at h
  by_contra! no
  have e := no (2*X) le_rfl (by omega)
  have f := no (4*X) (by omega) (by omega)
  unfold Falls at e f
  rw [show 2*X+2*X = 4*X by omega] at e
  rw [show 4*X+2*X = 6*X by omega] at f
  simp only [not_lt] at e f
  zify at e f
  have eg : (2:ℝ)*B*mass p T (2*X) (2*X) ≤ 2*X+2*(B:ℝ)*mass p T (4*X) (2*X) :=
    by exact_mod_cast e
  have fg : (2:ℝ)*B*mass p T (4*X) (2*X) ≤ 2*X+2*(B:ℝ)*mass p T (6*X) (2*X) :=
    by exact_mod_cast f
  linarith only [eg,fg,h,show (0:ℝ)<X by positivity]

theorem dip {k B : ℕ} (hb : 0 < B)
    (h : density p T (2*2^k) + 1/(B:ℝ) < density p T (2^k)) :
    ∃ z, Dip p T (2^k) B z := by
  obtain ⟨a,la,ua,f⟩ := initial (by positivity) hb h
  rw [← pow_succ'] at f
  obtain ⟨z,az,ze,r⟩ := f.focus
  rw [pow_succ'] at ze
  refine ⟨z,le_trans la az,lt_of_lt_of_le ze ua,?_⟩
  intro j l e
  rw [← pow_add] at e
  have el := Nat.pow_right_injective (by decide : 2 ≤ 2) e
  obtain ⟨b,ab,be,bz,zb,g⟩ := r (j+1) l (by omega)
  rw [pow_succ'] at be g
  rw [show 2*B*(2*2^j) = 4*2^j*B by ring] at g
  exact ⟨b,le_trans la ab,le_trans be ua,bz,zb,g⟩

end Erdos195.Billow
