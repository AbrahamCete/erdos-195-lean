import Erdos195.SpoolTable

/-!
# Transport under completely arbitrary fair shuffles

A flow imposes no lead bound between its two queues, no stationarity
across depths and no synchronization of timestamps. It only uses the
child order inside each of the two branches. The seed round is
equivalent to just two strict comparisons per level.
-/

namespace Erdos195.Spool

structure Flow (p : ℕ → Ranking) : Prop where
  inj : ∀ k, Function.Injective (p k)
  lift : ∀ (k : ℕ) (r x y : ℤ), (r = 0 ∨ r = 1) →
    p (k+1) x < p (k+1) y → p k (r-2*x) < p k (r-2*y)

def Gate (p : Ranking) : Prop := p 0 < p 1 ∧ p 1 < p (-2)

variable {p : ℕ → Ranking} {k : ℕ}

theorem Flow.shift (a : Flow p) (k : ℕ) : Flow (fun i => p (k+i)) where
  inj _ := a.inj _
  lift i r x y h e := a.lift (k+i) r x y h (by rwa [Nat.add_assoc])

theorem Flow.child (a : Flow p) (e : FourFree (p k)) :
    FourFree (p (k+1)) := by
  intro x y g h i
  have u := a.lift k 0 _ _ (.inl rfl) g
  have v := a.lift k 0 _ _ (.inl rfl) h
  have w := a.lift k 0 _ _ (.inl rfl) i
  rw [show 0-2*(2*y-x) = 2*(0-2*y)-(0-2*x) by omega] at v w
  rw [show 0-2*(3*y-2*x) = 3*(0-2*y)-2*(0-2*x) by omega] at w
  exact e _ _ u v w

theorem Flow.free (a : Flow p) (e : FourFree (p 0)) (k : ℕ) :
    FourFree (p k) := by
  induction k with
  | zero => exact e
  | succ _ h => exact a.child h

/-- 0 then 1 are necessarily the first two if just the gate opens
in that order at each depth. -/
theorem Flow.front (a : Flow p) (b : ∀ n, Gate (p n)) (k : ℕ) (x : ℤ)
    (n : ℕ) (m : -(n:ℤ) ≤ x) (t : x ≤ n) (h : x ≠ 0) (g : x ≠ 1) :
    p k 1 < p k x := by
  induction n generalizing k x with
  | zero => omega
  | succ n ih =>
    by_cases v : x = -1
    · have r := a.lift k 1 0 1 (.inr rfl) (b (k+1)).1
      rwa [show (1-2*0 : ℤ) = 1 by decide, show (1-2*1 : ℤ) = x by omega] at r
    by_cases z : x%2 = 0
    · let y := -(x/2)
      have e : x = 0-2*y := by unfold y; omega
      by_cases w : y = 1
      · rw [show x = -2 by omega]
        exact (b k).2
      have u := ih (k+1) y (by omega) (by omega) (by omega) w
      have r := a.lift k 0 1 y (.inl rfl) u
      rw [show (0-2*1 : ℤ) = -2 by decide,← e] at r
      exact (b k).2.trans r
    let y := (1-x)/2
    have e : x = 1-2*y := by unfold y; omega
    have u : p (k+1) 0 < p (k+1) y := by
      by_cases w : y = 1
      · exact w.symm ▸ (b (k+1)).1
      exact (b (k+1)).1.trans (ih _ y (by omega) (by omega) (by omega) w)
    have r := a.lift k 1 0 y (.inr rfl) u
    rwa [show (1-2*0 : ℤ) = 1 by decide, ← e] at r

theorem Flow.queues (a : Flow p) (b : ∀ n, Gate (p n)) : Queues p where
  inj := a.inj
  lift := a.lift
  seed k x l r h := by
    by_cases g : x = 1
    · exact g.symm ▸ (b k).1
    exact (b k).1.trans (a.front b k x 34 (by omega) (by omega) h g)
  next k x l r h g := a.front b k x 34 (by omega) (by omega) h g

end Erdos195.Spool
