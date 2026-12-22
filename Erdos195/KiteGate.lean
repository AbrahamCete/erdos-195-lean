import Erdos195.YardGrid

/-! # Two angular sectors and the marks at a shifted origin -/

namespace Erdos195.Kite

/-- Lower approaches to three have sign −1 and upper approaches +1. -/
def Side (σ : ℤ) := σ = -1 ∨ σ = 1

/-- Only the positive part of the clock is used. -/
def Mark (q : Ranking) (t : ℤ) := q t < q (2*t)

def Shot (σ : ℤ) (q : Ranking) (t e : ℤ) :=
  q (t-σ*e) < q (2*t) ∧ q (2*t) < q (3*t+σ*e)

/-- The clock has already been translated by minus the sign. Thus the
zero digit represents an actual deficit or surplus of two. -/
structure Gate (σ T : ℤ) (q : Ranking) : Prop where
  side : Side σ
  tall : 30 ≤ T
  sep : ∀ {x y : ℤ}, 1 ≤ x → x < y → q x ≠ q y
  warm : ∀ x : ℤ, T ≤ x → ∀ e : ℤ, 0 ≤ e → e ≤ 24 → q x < q (3*x+σ*e)
  quiet : ∀ t : ℤ, T ≤ t → ∀ e : ℤ, 0 ≤ e → e ≤ 2 → ¬ Shot σ q t e

/-- The extra angular budget at scale D. -/
def Window (σ T S D G : ℤ) (q : Ranking) :=
  ∀ x : ℤ, T ≤ x → 2*D ≤ x → x ≤ 6*S*D → ∀ e : ℤ, 0 ≤ e → e+2 ≤ G →
    q x < q (3*x+σ*e)

variable {σ T t e : ℤ} {q : Ranking}

theorem Gate.drop (h : Gate σ T q) (ht : T ≤ t) (m : Mark q t) :
    q (3*t) < q (2*t) := by
  have b := h.tall
  refine lt_of_le_of_ne (le_of_not_gt fun a => h.quiet t ht 0 le_rfl (by decide)
    (by simpa [Shot,Mark] using And.intro m a)) ?_
  exact (h.sep (by omega) (by omega)).symm

/-- The two edge comparisons needed for one digit. -/
def Arch (σ : ℤ) (q : Ranking) (t e : ℤ) :=
  q (t-σ*e) < q (3*t) ∧ q (2*t) < q (2*(3*t+σ*e))

theorem Gate.walk (h : Gate σ T q) (ht : T+2 ≤ t) (a : 0 ≤ e) (b : e ≤ 2) :
    Arch σ q t e := by
  have v := h.tall
  have l := h.warm (t-σ*e) (by rcases h.side with rfl|rfl <;> omega)
    (3*e) (by omega) (by omega)
  have r := h.warm (2*t) (by omega) (2*e) (by omega) (by omega)
  rw [show 3*(t-σ*e)+σ*(3*e) = 3*t by ring] at l
  rw [show 3*(2*t)+σ*(2*e) = 2*(3*t+σ*e) by ring] at r
  exact ⟨l,r⟩

theorem Window.arch {S D G : ℤ} (h : Window σ T S D G q)
    (s : Side σ) (v : 1 ≤ T) (ht : T+3*D ≤ t) (u : t ≤ 3*S*D)
    (a : 0 ≤ e) (b : e ≤ D) (c : 3*e+2 ≤ G) :
    Arch σ q t e := by
  have z : 2*t ≤ 6*S*D := by linarith
  have l := h (t-σ*e) (by rcases s with rfl|rfl <;> omega)
    (by rcases s with rfl|rfl <;> omega) (by rcases s with rfl|rfl <;> omega) (3*e) (by omega) c
  have r := h (2*t) (by omega) (by omega) (by omega) (2*e) (by omega) (by omega)
  rw [show 3*(t-σ*e)+σ*(3*e) = 3*t by ring] at l
  rw [show 3*(2*t)+σ*(2*e) = 2*(3*t+σ*e) by ring] at r
  exact ⟨l,r⟩

theorem Gate.first (h : Gate σ T q) (ht : T ≤ t) (m : Mark q t)
    (c : Arch σ q t e) : q (t-σ*e) < q (2*t) :=
  lt_trans c.1 (h.drop ht m)

theorem Gate.slide (h : Gate σ T q) (ht : T ≤ t) (m : Mark q t)
    (c : Arch σ q t e) (f : ¬ Shot σ q t e) : Mark q (3*t+σ*e) :=
  lt_of_le_of_lt (le_of_not_gt fun v => f ⟨h.first ht m c,v⟩) c.2

theorem Gate.digit (h : Gate σ T q) (ht : T+2 ≤ t) (m : Mark q t)
    (a : 0 ≤ e) (b : e ≤ 2) : Mark q (3*t+σ*e) :=
  h.slide (by omega) m (h.walk ht a b) (h.quiet t (by omega) e a b)

end Erdos195.Kite
