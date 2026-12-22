import Erdos195.KiteSeed

/-! # Propagating intervals of marks and bounding both fronts -/

namespace Erdos195.Kite

variable {σ T s D k : ℤ} {q : Ranking}

/-- k consecutive marked points starting at sD, in the chosen direction. -/
structure Band (σ s D k : ℤ) (q : Ranking) : Prop where
  size : D ≤ k
  run : ∀ i : ℤ, 0 ≤ i → i < k → Mark q (s*D+σ*i)

structure Track (σ T s : ℤ) (q : Ranking) : Prop extends Gate σ T q where
  high : 10*T ≤ s

theorem Band.base (m : Mark q s) : Band σ s 1 1 q := by
  refine ⟨le_rfl,fun i a b => ?_⟩
  have : i = 0 := by omega
  simpa [this] using m

theorem Track.low (h : Track σ T s q) (d : 1 ≤ D) : 10*T*D ≤ s*D :=
  mul_le_mul_of_nonneg_right h.high (by omega)

theorem Track.bounds (h : Track σ T s q) (d : 1 ≤ D) (b : Band σ s D k q) :
    (T+3)*D ≤ s*D+σ*k ∧ s*D+σ*k ≤ 3*(s*D) ∧ k ≤ 2*(s*D) := by
  have z := h.tall
  have low := h.low d
  have g : T ≤ T*D := by nlinarith
  have f : 30*D ≤ T*D := by nlinarith
  have j := b.size
  rcases h.side with rfl|rfl
  · obtain ⟨u,l,r,v⟩ := h.gap (show T+2 ≤ (T+3)*D by nlinarith)
    have c : s*D-u ≥ k := by
      by_contra! e
      exact v (by simpa using b.run (s*D-u) (by nlinarith) e)
    refine ⟨?_,?_,?_⟩ <;> nlinarith
  obtain ⟨u,l,r,v⟩ := h.gap (show T+2 ≤ s*D by nlinarith)
  have c : u-s*D ≥ k := by
    by_contra! e
    have := b.run (u-s*D) (by omega) e
    rw [show s*D+1*(u-s*D)=u by ring] at this
    exact v this
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem Track.inner (h : Track σ T s q) (d : 1 ≤ D) (b : Band σ s D k q)
    {i : ℤ} (l : 0 ≤ i) (r : i ≤ k) : T+3*D ≤ s*D+σ*i := by
  have m := (h.bounds d b).1
  have z := h.tall
  have g := h.low d
  rcases h.side with rfl|rfl <;> nlinarith

theorem Track.extend (h : Track σ T s q) (d : 1 ≤ D) (b : Band σ s D k q) :
    Band σ s (3*D) (3*k) q := by
  have u := b.size
  refine ⟨by omega,fun i a c => ?_⟩
  have z := h.inner d b (show 0 ≤ i/3 by omega) (by omega)
  have m := h.digit (by omega) (b.run (i/3) (by omega) (by omega))
    (show 0 ≤ i%3 by omega) (by omega)
  rw [show 3*(s*D+σ*(i/3))+σ*(i%3) = s*(3*D)+σ*i by
    have eq : 3*(i/3)+i%3=i := by omega
    linear_combination σ * eq] at m
  exact m

end Erdos195.Kite
