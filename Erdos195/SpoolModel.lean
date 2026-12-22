import Erdos195.Prefix

/-!
# Nonstationary negative-base queues

The two images of x are −2x and 1−2x. The order inside each image
must be the order one level down; the interleaving is arbitrary and
may change with the level. Ranks need not be consecutive. The
first-round rule asks only that the two copies of zero appear first,
in that order. A weaker finite-window version is enough here.
-/

namespace Erdos195.Spool

/-- All entries are compared using their row's own time scale. -/
structure Queues (p : ℕ → Ranking) : Prop where
  inj : ∀ k, Function.Injective (p k)
  seed : ∀ k x, -34 ≤ x → x ≤ 34 → x ≠ 0 → p k 0 < p k x
  next : ∀ k x, -34 ≤ x → x ≤ 34 → x ≠ 0 → x ≠ 1 → p k 1 < p k x
  lift : ∀ (k : ℕ) (r x y : ℤ), (r = 0 ∨ r = 1) →
    p (k+1) x < p (k+1) y → p k (r-2*x) < p k (r-2*y)

/-- Only four descents to child comparisons are used by the finite test. -/
structure Frame where
  p : ℕ → Ranking
  data : Queues p
  free : FourFree (p 0)
  pivot : p 0 (-2) < p 0 (-1)

namespace Frame

variable (f : Frame)

def L (k : ℕ) (x y : ℤ) := f.p k x < f.p k y

theorem rev {k : ℕ} {x y : ℤ} (e : x ≠ y) (h : f.L k y x → False) : f.L k x y :=
  lt_of_le_of_ne (le_of_not_gt h) ((f.data.inj k).ne e)

theorem lift (k : ℕ) (r x y u v : ℤ)
    (e : (r = 0 ∨ r = 1) ∧ r-2*x = u ∧ r-2*y = v) (h : f.L (k+1) x y) :
    f.L k u v := by
  rw [← e.2.1, ← e.2.2]
  exact f.data.lift k r x y e.1 h

theorem first (k : ℕ) (x : ℤ) (e : -34 ≤ x ∧ x ≤ 34 ∧ x ≠ 0) : f.L k 0 x :=
  f.data.seed _ _ e.1 e.2.1 e.2.2

theorem second (k : ℕ) (x : ℤ) (e : -34 ≤ x ∧ x ≤ 34 ∧ x ≠ 0 ∧ x ≠ 1) : f.L k 1 x :=
  f.data.next _ _ e.1 e.2.1 e.2.2.1 e.2.2.2

theorem cycle (x y z : ℤ) (a : f.L 0 x y) (b : f.L 0 y z) (c : f.L 0 z x) :
    False := lt_irrefl _ (a.trans (b.trans c))

theorem walk (x y z w : ℤ) (e : 2*y-x = z ∧ 3*y-2*x = w)
    (a : f.L 0 x y) (b : f.L 0 y z) (c : f.L 0 z w) : False := by
  rw [← e.1] at b c
  rw [← e.2] at c
  exact f.free _ _ a b c

end Frame
end Erdos195.Spool
