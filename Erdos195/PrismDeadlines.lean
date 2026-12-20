import Erdos195.PrismRado

/-! # Exact remaining alternatives with arbitrarily sparse rank budgets -/

namespace Erdos195.Prism
open Mantissa

namespace Ladder
variable (L : Ladder)

/-- A visit may use all the time up to the **next** interval. This is
strictly weaker than requiring exact interval prefixes. -/
def due (x : ℤ) := 2 * L.R (L.slot x + 1)

def Widens (g : ℕ → ℕ → ℕ) := ∀ i, g i (L.R i) ≤ L.R (i+1)

theorem fits {f : ℕ ≃ ℤ} (hf : Cuts L.R f) (x : ℤ) :
    f.symm x < L.due x := by
  apply (hf (L.slot x+1) x).mpr
  exact mag_lt.mp ((L.here x).trans_le (L.mono (Nat.le_succ _)))

theorem budget (p : Ranking) (g : ℕ → ℕ → ℕ) :
    ∃ L : Ladder, L.Widens g ∧ ∀ x, p x < L.due x := by
  let bill (r : ℕ) := (Finset.Ico (-(r:ℤ)) r).sup p
  let step (i r : ℕ) := 5*r + g i r + bill r + 1
  let R : ℕ → ℕ := Nat.rec 1 step
  have he (i : ℕ) : R (i+1) = 5*R i + g i (R i) + bill (R i) + 1 := rfl
  let P : Ladder := ⟨R, Nat.zero_lt_one, fun i => by have := he i; omega⟩
  refine ⟨P,fun i => ?_,fun x => ?_⟩
  · change g i (R i) ≤ R (i+1)
    have := he i
    omega
  have hs : p x ≤ bill (R (P.slot x)) :=
    Finset.le_sup (f := p) (Finset.mem_Ico.mpr (mag_lt.mp (P.here x)))
  change p x < 2 * R (P.slot x + 1)
  have := he (P.slot x)
  omega

end Ladder

theorem three_deadlines (g : ℕ → ℕ → ℕ) :
    3 = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} ↔
      ∃ L : Ladder, L.Widens g ∧ ∀ W : Finset ℤ, Feasible L.due W := by
  rw [three_iff]
  constructor
  · rintro ⟨p,hi,hf⟩
    obtain ⟨L,hg,hp⟩ := Ladder.budget p g
    exact ⟨L,hg,(compact _).mpr ⟨p,hi,hp,hf⟩⟩
  rintro ⟨L,_,h⟩
  obtain ⟨p,hi,_,hf⟩ := (compact _).mp h
  exact ⟨p,hi,hf⟩

theorem four_deadlines (g : ℕ → ℕ → ℕ) :
    4 = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} ↔
      ∀ L : Ladder, L.Widens g → ∃ W : Finset ℤ, ¬ Feasible L.due W := by
  have h : 4 = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} ↔
      ¬ 3 = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
    constructor
    · intro h4 h3
      exact (by decide : (3:ℕ) ≠ 4) (h3.trans h4.symm)
    exact three_or_four.resolve_left
  rw [h, three_deadlines g]
  push Not
  rfl

end Erdos195.Prism
