import Erdos195.Prefix

/-!
# Negative-base queues with different shuffles at every node

The k-digit representatives are the interval starting at low k,
of length 2^k. In the progression with representative r, consider
the local coordinates t ↦ r + (−2)^k t. A round compares coordinates
0 and 1 against later emissions. No comparison ever needs to be
transported from one node to a sibling.
-/

namespace Erdos195.Bobbin

def low : ℕ → ℤ
  | 0 => 0
  | k+1 => -2 * (low k + 2^k - 1)

def Valid (k : ℕ) (r : ℤ) := low k ≤ r ∧ r < low k + 2^k

instance (k : ℕ) (r : ℤ) : Decidable (Valid k r) := by
  unfold Valid
  infer_instance

def slot (k : ℕ) (r t : ℤ) := r + (-2)^k*t

def Round (p : Ranking) (k : ℕ) (r t : ℤ) : Prop :=
  p r < p (slot k r t) ∧ (t ≠ 1 → p (slot k r 1) < p (slot k r t))

def Local (p : Ranking) : Prop :=
  ∀ k r t, k < 6 → Valid k r → t ≠ 0 →
    -40 ≤ slot k r t → slot k r t ≤ 40 → Round p k r t

structure Frame where
  p : Ranking
  inj : Function.Injective p
  free : FourFree p
  rounds : Local p
  pivot : p (-2) < p (-1)

namespace Frame

variable (f : Frame)

def L (x y : ℤ) := f.p x < f.p y

theorem rev {x y : ℤ} (e : x ≠ y) (h : f.L y x → False) : f.L x y :=
  lt_of_le_of_ne (le_of_not_gt h) (f.inj.ne e)

theorem mark (k : ℕ) (r t u x : ℤ)
    (e : k < 6 ∧ Valid k r ∧ t ≠ 0 ∧ -40 ≤ x ∧ x ≤ 40 ∧
        slot k r t = x ∧ (u = r ∨ (t ≠ 1 ∧ u = slot k r 1))) :
    f.L u x := by
  rcases e with ⟨k',a,b,c,d,rfl,h⟩
  have w := f.rounds k r t k' a b c d
  rcases h with rfl|⟨g,rfl⟩
  · exact w.1
  · exact w.2 g

theorem cycle (x y z : ℤ) (a : f.L x y) (b : f.L y z) (c : f.L z x) :
    False := lt_irrefl _ (a.trans (b.trans c))

theorem walk (x y z w : ℤ) (e : 2*y-x = z ∧ 3*y-2*x = w)
    (a : f.L x y) (b : f.L y z) (c : f.L z w) : False := by
  rw [← e.1] at b c
  rw [← e.2] at c
  exact f.free _ _ a b c

end Frame
end Erdos195.Bobbin
