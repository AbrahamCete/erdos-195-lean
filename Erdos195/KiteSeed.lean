import Erdos195.KiteGate

/-! # A mark must exist, but marks cannot fill an entire factor of three -/

namespace Erdos195.Kite

variable {σ T x : ℤ} {q : Ranking}

theorem bottom (q : Ranking) (x : ℤ) :
    ∃ t : ℤ, x ≤ t ∧ ∀ u : ℤ, x ≤ u → q t ≤ q u := by
  classical
  have v : ∃ n : ℕ, ∃ t : ℤ, x ≤ t ∧ q t = n := ⟨_,x,le_rfl,rfl⟩
  obtain ⟨s,a,b⟩ := Nat.find_spec v
  refine ⟨s,a,fun u c => ?_⟩
  rw [b]
  exact Nat.find_min' v ⟨u,c,rfl⟩

theorem Gate.seed (h : Gate σ T q) : ∃ s : ℤ, 10*T ≤ s ∧ Mark q s := by
  obtain ⟨s,a,b⟩ := bottom q (10*T)
  have := h.tall
  exact ⟨s,a,lt_of_le_of_ne (b (2*s) (by omega)) (h.sep (by omega) (by omega))⟩

/-- Rounding the next rung to an even integer makes the descent infinite;
no divisibility assumption on the initial mark is needed. -/
theorem Gate.no_tail (h : Gate σ T q) (hx : T+2 ≤ x)
    (m : ∀ t : ℤ, x ≤ t → Mark q t) : False := by
  obtain ⟨t,a,b⟩ := bottom (fun i => q (2*i)) x
  have c := h.tall
  let e := t%2
  have l : 0 ≤ e := by dsimp [e];omega
  have r : e ≤ 1 := by dsimp [e];omega
  have v : T+2 ≤ t := by omega
  have f := h.first (by omega) (m t a) (h.walk v l (by omega))
  have g : 2*((3*t+σ*e)/2)=3*t+σ*e := by
    rcases h.side with rfl|rfl <;> dsimp [e] <;> omega
  have w : 2*t < 3*t+σ*e := by rcases h.side with rfl|rfl <;> omega
  have y : q (2*t) ≤ q (2*((3*t+σ*e)/2)) := b _ (by omega)
  rw [g] at y
  exact h.quiet t (by omega) e l (by omega) ⟨f,lt_of_le_of_ne y (h.sep (by omega) w)⟩

theorem Side.split (a : Side σ) {y : ℤ} (hy : 3*x < y) (hx : 2 ≤ x) :
    ∃ t e : ℤ, x ≤ t ∧ t < y ∧ 0 ≤ e ∧ e ≤ 2 ∧ y = 3*t+σ*e := by
  rcases a with rfl|rfl
  · exact ⟨(y+2)/3,3*((y+2)/3)-y,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨y/3,y%3,by omega,by omega,by omega,by omega,by omega⟩

theorem Gate.gap (h : Gate σ T q) (hx : T+2 ≤ x) :
    ∃ t : ℤ, x ≤ t ∧ t ≤ 3*x ∧ ¬ Mark q t := by
  by_contra! no
  apply h.no_tail hx
  have z := h.tall
  have aux : ∀ n : ℕ, ∀ t : ℤ, x ≤ t → t.toNat = n → Mark q t := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t a b
      by_cases c : t ≤ 3*x
      · exact no t a c
      obtain ⟨u,e,v,w,r,s,g⟩ := h.side.split (lt_of_not_ge c) (by omega)
      have m := ih u.toNat (by omega) u v rfl
      rw [g]
      exact h.digit (by omega) m r s
  exact fun t a => aux _ t a rfl

end Erdos195.Kite
