import Erdos195.BeaconHop

/-!
# Long odd chords from a single chosen child

At an odd chord exactly one endpoint belongs to the chosen parity.
Only that endpoint has to carry the remaining margin. Moving the
other endpoint by two shortens the chord without spending any margin.
-/

namespace Erdos195.Sail
open Chord

variable {p : Ranking} {x y u v L U r G Q A : ℤ} {n : ℕ}

/-- The only long comparisons supplied by the child. -/
def Pilot (p : Ranking) (L U r Q : ℤ) := ∀ x y m, Band L U x → Band L U y →
    x%2 = r → y = x+2*m → m%2 = 1 → |m| ≤ Q → Fast p 2 x → p x < p y

def margin (G : ℤ) (n : ℕ) := 4*G*n + 3*G

theorem margin_next (G : ℤ) (n : ℕ) : margin G (n+1) = margin G n + 4*G := by
  unfold margin;push_cast;ring

theorem margin_big (hg : 1 ≤ G) (n : ℕ) : 3*G ≤ margin G n := by
  unfold margin
  exact le_add_of_nonneg_left (by positivity)

def Pad (L U r A x y : ℤ) :=
  (x%2 = r → Core L U A x) ∧ (y%2 = r → Core L U A y)

theorem Pad.swap (h : Pad L U r A x y) : Pad L U r A y x := h.symm

theorem Pad.near (h : Pad L U r A x y) (hr : 0 ≤ r ∧ r < 2)
    (ho : (y-x)%2 = 1) (hg : |y-x| ≤ G) (ha : 3*G ≤ A) : Band L U x := by
  have := abs_le.mp hg
  by_cases hx : x%2 = r
  · have := h.1 hx;unfold Core Band at *;omega
  · have := h.2 (by omega);unfold Core Band at *;omega

/-- Long motion may start at a reflected endpoint; the total displacement
of the charged endpoint is at most four times the original gap bound. -/
theorem Pad.spend (h : Pad L U r (margin G (n+1)) x y)
    (hu : |u-x| ≤ 4*G) (hv : |v-y| ≤ 4*G)
    (eu : u%2 = x%2) (ev : v%2 = y%2) : Pad L U r (margin G n) u v := by
  rw [margin_next] at h
  have := abs_le.mp hu
  have := abs_le.mp hv
  constructor
  · intro ht
    have := h.1 (eu.symm.trans ht)
    unfold Core Band at *
    omega
  · intro ht
    have := h.2 (ev.symm.trans ht)
    unfold Core Band at *
    omega

def Run (p : Ranking) (L U r Q G : ℤ) (n : ℕ) :=
  ∀ x y, Pad L U r (margin G n) x y → (y-x)%2 = 1 → |y-x| ≤ G →
    2*|y-x| ≤ n*Q+2 → Fast p 1 x → p x < p y

def Shorter (p : Ranking) (L U r G : ℤ) (n : ℕ) (g : ℤ) :=
  ∀ x y, Pad L U r (margin G n) x y → (y-x)%2 = 1 → |y-x| < g →
    Fast p 1 x → p x < p y

theorem shift (hg : 1 < |y-x|) :
    ∃ m : ℤ, m%2 = 1 ∧ |m| ≤ 1 ∧ |y-x-2*m| < |y-x| := by
  simp only [abs_eq_max_neg] at hg ⊢
  by_cases h : x < y
  · exact ⟨1,by decide,by decide,by omega⟩
  · exact ⟨-1,by decide,by decide,by omega⟩

end Erdos195.Sail
