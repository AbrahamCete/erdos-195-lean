import Erdos195.SpoolShift

/-!
# No fair negative-base flow can keep the first round

A finite tie-break obstruction forces a descent. Always following the
odd branch places every step of the descent on the *same* clock;
the order of the natural numbers then supplies the contradiction.
-/

namespace Erdos195.Spool

variable {p : ℕ → Ranking} {k : ℕ}

theorem Queues.drop (a : Queues p) (e : FourFree (p 0)) :
    p 1 (-2) < p 1 2 ∧ p 0 (-3) < p 0 (-2) := by
  have v : p 0 (-1) < p 0 (-2) := by
    rcases lt_or_gt_of_ne ((a.inj 0).ne (show (-1:ℤ) ≠ -2 by decide)) with w|w
    · exact w
    exact (impossible ⟨p,a,e,w⟩).elim
  have u := a.seed 0 (-1) (by decide) (by decide) (by decide)
  have w := e 0 (-1) u
  rw [show (2*(-1)-0 : ℤ) = -2 by decide,
      show (3*(-1)-2*0 : ℤ) = -3 by decide] at w
  have z := a.lift 1 0 1 (-1) (.inl rfl)
    (a.next 2 (-1) (by decide) (by decide) (by decide) (by decide))
  rw [show (0-2*1 : ℤ) = -2 by decide, show (0-2*(-1) : ℤ) = 2 by decide] at z
  exact ⟨z,lt_of_le_of_ne (le_of_not_gt (w v)) ((a.inj 0).ne (by decide))⟩

/-- Compose the first k odd branches. -/
def spine : ℕ → ℤ → ℤ
  | 0, x => x
  | k+1, x => spine k (1-2*x)

theorem Flow.project (a : Flow p) (k : ℕ) {x y : ℤ} (e : p k x < p k y) :
    p 0 (spine k x) < p 0 (spine k y) := by
  induction k generalizing x y with
  | zero => exact e
  | succ k ih => exact ih (a.lift k 1 _ _ (.inr rfl) e)

theorem Flow.step (a : Flow p) (b : ∀ i, Gate (p i)) (e : FourFree (p 0))
    (k : ℕ) : p 0 (spine (k+1) (-2)) < p 0 (spine k (-2)) := by
  have w := (a.shift k).queues (fun i => b (k+i))
  obtain ⟨r,s⟩ := w.drop (a.free e k)
  have u := a.lift k 1 (-2) 2 (.inr rfl) r
  rw [show (1-2*2 : ℤ) = -3 by decide] at u
  exact a.project k (u.trans s)

/-- No fixed rule for interleaving is assumed, even at consecutive levels. -/
theorem Flow.obstruction (a : Flow p) (b : ∀ i, Gate (p i)) :
    ¬ FourFree (p 0) := by
  intro e
  have h (k : ℕ) : k + p 0 (spine k (-2)) ≤ p 0 (-2) := by
    induction k with
    | zero => simp [spine]
    | succ k ih =>
      have := a.step b e k
      omega
  have := h (p 0 (-2)+1)
  omega

theorem Flow.recur (a : Flow p) (e : FourFree (p 0)) (K : ℕ) :
    ∃ k ≥ K, ¬ Gate (p k) := by
  by_contra! h
  exact (a.shift K).obstruction (fun i => h (K+i) (by omega)) (a.free e K)

private theorem grows {q : Ranking} {f : ℤ → ℤ} (i : Function.Injective q)
    (h : ∀ x y, q x < q y → q (f x) < q (f y)) {x : ℤ} (u : x ≠ f x) :
    q x < q (f x) := by
  have t (n : ℕ) (y : ℤ) (e : q y ≤ n) : q y ≤ q (f y) := by
    induction n generalizing y with
    | zero => omega
    | succ n ih =>
      by_contra! w
      exact (h _ _ w).not_ge (ih _ (by omega))
  exact lt_of_le_of_ne (t _ x le_rfl) (i.ne u)

/-- In particular, even an arbitrary stationary queue with unbounded
lag between emissions cannot work. The initial gate is automatic. -/
theorem stationary {q : Ranking} (i : Function.Injective q)
    (s : ∀ (r x y : ℤ), (r = 0 ∨ r = 1) → q x < q y → q (r-2*x) < q (r-2*y)) :
    ¬ FourFree q := by
  have f : Flow (fun _ => q) := ⟨fun _ => i,fun _ => s⟩
  have a := grows (f := fun z => 1-2*z) i (fun x y => s _ x y (.inr rfl))
    (x := 0) (by decide)
  have b := grows (f := fun z => 0-2*z) i (fun x y => s _ x y (.inl rfl))
    (x := 1) (by decide)
  rw [show (1-2*0 : ℤ) = 1 by decide] at a
  rw [show (0-2*1 : ℤ) = -2 by decide] at b
  exact f.obstruction (fun _ => ⟨a,b⟩)

end Erdos195.Spool
