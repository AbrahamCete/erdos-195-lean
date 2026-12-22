import Erdos195.KiteGate

/-! # Clearing the two anchor inequalities by a common power of three -/

namespace Erdos195.Kite

variable {σ T x y e : ℤ} {q : Ranking}

/-- Fill every additive displacement between the two extremes. -/
theorem Gate.open_run (h : Gate σ T q) (hx : T ≤ x) (j : ℕ) (u : 0 ≤ e)
    (v : e ≤ 12*((3:ℤ)^j-1)) :
    q x ≤ q (3^j*x+σ*e) ∧ (0 < j → q x < q (3^j*x+σ*e)) := by
  induction j generalizing e with
  | zero =>
    have : e = 0 := by simp at v;omega
    simp [this]
  | succ j ih =>
    let P := (3:ℤ)^j
    have d : 1 ≤ P := by dsimp [P];exact one_le_pow₀ (by decide)
    rw [pow_succ] at v ⊢
    let a := min (12*(P-1)) (e/3)
    have l : 0 ≤ a := by dsimp [a];omega
    have r : a ≤ 12*(P-1) := min_le_left _ _
    have c := (ih l r).1
    have t : 30 ≤ x := le_trans h.tall hx
    have f : 12*(P-1) ≤ P*x-x := by nlinarith
    have m : T ≤ P*x+σ*a := by rcases h.side with rfl|rfl <;> omega
    have b : e-3*a ≤ 24 := by
      change e ≤ 12*(P*3-1) at v
      dsimp [a];omega
    have o := h.warm _ m (e-3*a) (by dsimp [a];omega) b
    rw [show 3*(P*x+σ*a)+σ*(e-3*a)=P*3*x+σ*e by ring] at o
    exact ⟨le_of_lt (lt_of_le_of_lt c o),fun _ => lt_of_le_of_lt c o⟩

theorem Gate.rung {P : ℤ} (h : Gate σ T q) (hx : T ≤ x)
    (p : 3 ≤ P) (r : ∃ j : ℕ, P = 3^j)
    (l : 0 ≤ σ*(y-P*x)) (u : σ*(y-P*x) ≤ 6*P) :
    q x < q y := by
  obtain ⟨j,rfl⟩ := r
  have a : 0 < j := by
    by_contra! e
    have : j = 0 := by omega
    simp [this] at p
  have o := (h.open_run hx j l (by omega)).2 a
  rw [show 3^j*x+σ*(σ*(y-3^j*x))=y by
    rcases h.side with rfl|rfl <;> ring] at o
  exact o

end Erdos195.Kite
