import Erdos195.Prefix

/-!
# Nonstationary signed binary queues

The direction at level zero is positive in local coordinates. The five
low bits of n, read least significant first, tell whether to flip the
direction at each of the next five levels. At each level the first
representatives form an interval; each representative and one more
stride must be the first two in that class. No other comparison needs
to be shared between rows.
-/

namespace Erdos195.Reel

def turn (n : ℕ) : ℤ := if n % 2 = 0 then 2 else -2

def stride (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | k+1 => turn n * stride (n/2) k

def low (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => low n k + min 0 (stride n k)

def Valid (n k : ℕ) (r : ℤ) := low n k ≤ r ∧ r < low n k + 2^k

instance (n k : ℕ) (r : ℤ) : Decidable (Valid n k r) := by
  unfold Valid
  infer_instance

def Round (p : Ranking) (d r t : ℤ) :=
  p r < p (r+d*t) ∧ (t ≠ 1 → p (r+d) < p (r+d*t))

def Local (p : Ranking) (n : ℕ) : Prop :=
  ∀ k r t, k < 6 → Valid n k r → t ≠ 0 →
    -58 ≤ r+stride n k*t → r+stride n k*t ≤ 58 → Round p (stride n k) r t

/-- Two possible locations of the upper clock. In 13 of the 16
states there is just one. -/
def pocket : ℕ → ℤ × ℤ
  | 0 => (4,4)
  | 1 => (-7,-7)
  | 2 => (4,5)
  | 3 => (-3,8)
  | 4 => (-2,-2)
  | 5 => (2,2)
  | 6 => (4,4)
  | 7 => (7,8)
  | 8 => (-3,-3)
  | 9 => (2,2)
  | 10 => (-2,-2)
  | 11 => (-3,-3)
  | 12 => (-2,-2)
  | 13 => (2,2)
  | 14 => (-2,-2)
  | _ => (2,2)

def cap (p : Ranking) (n : ℕ) := min (p (pocket n).1) (p (pocket n).2)

def child (p : Ranking) (n : ℕ) : Ranking := fun i => p (1 + turn n * i)

/-- Compare the current pocket with the new pocket in the second child. -/
def Yields (n : ℕ) : Prop :=
  ∀ p : Ranking, Function.Injective p → FourFree p → Local p n →
    cap (child p n) (n/2) ≤ cap p (n%16)

structure Frame (n : ℕ) (u : ℤ) where
  p : Ranking
  inj : Function.Injective p
  free : FourFree p
  rounds : Local p n
  loss : p u < cap (child p n) (n/2)

namespace Frame

variable {n : ℕ} {u : ℤ} (f : Frame n u)

def L (x y : ℤ) := f.p x < f.p y

theorem rev {x y : ℤ} (e : x ≠ y) (h : f.L y x → False) : f.L x y :=
  lt_of_le_of_ne (le_of_not_gt h) (f.inj.ne e)

theorem mark (k : ℕ) (r t a x : ℤ)
    (e : k < 6 ∧ Valid n k r ∧ t ≠ 0 ∧ -58 ≤ x ∧ x ≤ 58 ∧
        r+stride n k*t = x ∧ (a = r ∨ (t ≠ 1 ∧ a = r+stride n k))) :
    f.L a x := by
  obtain ⟨k',w,ne,lo,hi,rfl,h⟩ := e
  have v := f.rounds k r t k' w ne lo hi
  rcases h with rfl|⟨g,rfl⟩
  · exact v.1
  · exact v.2 g

theorem target (x : ℤ)
    (e : x = 1+turn n*(pocket (n/2)).1 ∨ x = 1+turn n*(pocket (n/2)).2) :
    f.L u x := by
  rcases e with rfl|rfl
  · exact f.loss.trans_le (min_le_left _ _)
  · exact f.loss.trans_le (min_le_right _ _)

theorem cycle (x y z : ℤ) (a : f.L x y) (b : f.L y z) (c : f.L z x) :
    False := lt_irrefl _ (a.trans (b.trans c))

theorem walk (x y z w : ℤ) (e : 2*y-x = z ∧ 3*y-2*x = w)
    (a : f.L x y) (b : f.L y z) (c : f.L z w) : False := by
  rw [← e.1] at b c
  rw [← e.2] at c
  exact f.free _ _ a b c

theorem pass (a : Frame n (pocket (n%16)).1 → False)
    (b : Frame n (pocket (n%16)).2 → False) : Yields n := by
  intro p i h r
  exact le_min (le_of_not_gt (fun z => a ⟨p,i,h,r,z⟩))
    (le_of_not_gt (fun z => b ⟨p,i,h,r,z⟩))

end Frame
end Erdos195.Reel
