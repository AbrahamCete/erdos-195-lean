import Erdos195.LoomRank

/-!
# The local two-queue test

An odd step alternates between two child streams. If visits one and
two are in the dispatch history, a candidate for visit three is
blocked until the opposite child has emitted its forced fourth site.
Even steps pass to a child with strictly smaller absolute step.
-/

namespace Erdos195.Loom.Machine

variable {ι : Type} (s : Machine ι)

/-- Parent timestamp of a local child coordinate. -/
def time (a : ι) (j x : ℤ) := s.slot a j (s.rank (s.go a j) x)

/-- Test both orientations. No hypothetical future order on the
other child is required: the conclusion tests the history at visit three. -/
def Clear (a : ι) : Prop :=
  ∀ i j x y, Bit i → Bit j → i ≠ j →
    s.time a i x < s.time a j y →
    s.time a j y < s.time a i (2*y-x+i-j) →
    s.time a j (3*y-2*x+i-j) < s.time a i (2*y-x+i-j)

private theorem third (i j x y : ℤ) :
    2*(j-2*y)-(i-2*x) = i-2*(2*y-x+i-j) := by omega

private theorem fourth (i j x y : ℤ) :
    3*(j-2*y)-2*(i-2*x) = j-2*(3*y-2*x+i-j) := by omega

theorem clear_of_free (a : ι) (e : FourFree (s.rank a)) : s.Clear a := by
  intro i j x y hi hj ne h g
  have b := e (i-2*x) (j-2*y)
  rw [third, fourth, s.lift a hi, s.lift a hj, s.lift a hi, s.lift a hj] at b
  exact lt_of_le_of_ne (le_of_not_gt (b h g)) (s.separate _ hj hi (Ne.symm ne) _ _)

theorem free_of_clear (e : ∀ a, s.Clear a) (a : ι) : FourFree (s.rank a) := by
  have aux (n : ℕ) (u : ι) (x y : ℤ) (b : (x-y).natAbs ≤ n)
      (g : s.rank u x < s.rank u y)
      (h : s.rank u y < s.rank u (2*y-x))
      (w : s.rank u (2*y-x) < s.rank u (3*y-2*x)) : False := by
    induction n generalizing u x y with
    | zero =>
      rw [show x = y by omega] at g
      exact g.false
    | succ n ih =>
      have ne : x ≠ y := fun v => g.ne (congrArg _ v)
      have t := bit x
      have l := bit y
      have rx := recover x
      have ry := recover y
      have cx : 2*y-x = x%2-2*(2*tail y-tail x+x%2-y%2) := by omega
      have dx : 3*y-2*x = y%2-2*(3*tail y-2*tail x+x%2-y%2) := by omega
      rw [s.unfold_rank u x, s.unfold_rank u y] at g
      rw [s.unfold_rank u y, cx, s.lift u t] at h
      rw [cx, dx, s.lift u t, s.lift u l] at w
      by_cases k : x%2 = y%2
      · rw [← k] at g
        rw [← k, add_sub_cancel_right] at h
        rw [← k, add_sub_cancel_right, add_sub_cancel_right] at w
        have m := s.strict u t
        exact ih (s.go u (x%2)) (tail x) (tail y) (by omega)
          (m.lt_iff_lt.mp g) (m.lt_iff_lt.mp h) (m.lt_iff_lt.mp w)
      exact w.not_ge (e u _ _ _ _ t l k g h).le
  exact fun x y => aux _ a x y le_rfl

theorem all_iff : (∀ a, FourFree (s.rank a)) ↔ ∀ a, s.Clear a :=
  ⟨fun h a => s.clear_of_free a (h a), fun e a => s.free_of_clear e a⟩

end Erdos195.Loom.Machine
