import Erdos195.FerryChart

/-!
# A finite test for two competing exterior anchors

All comparisons used below are on the *opposite* ray starting at
row coordinate 2. No activation times at either anchor are needed.
-/

namespace Erdos195.Winch
open Erdos195.RayMerge

structure Frame where
  q : Ray
  separate : ∀ x y, 2 ≤ x → 2 ≤ y → x ≠ y → q x ≠ q y
  stop : ∀ x y z w, 2 ≤ x → 2 ≤ y → 2 ≤ z → 2 ≤ w →
    x+z = y+y → y+w = z+z → q x < q y → q y < q z → q z < q w → False
  grow : ∀ x y, 2 ≤ x → 2*x ≤ y → y ≤ 2*x+1 → y ≤ 50 → q x < q y

namespace Frame

variable (f : Frame)

def L (x y : ℕ) := f.q x < f.q y

theorem rev {x y : ℕ} (e : 2 ≤ x ∧ 2 ≤ y ∧ x ≠ y) (h : f.L y x → False) :
    f.L x y :=
  lt_of_le_of_ne (le_of_not_gt h) (f.separate _ _ e.1 e.2.1 e.2.2)

theorem lift (x y : ℕ) (e : 2 ≤ x ∧ 2*x ≤ y ∧ y ≤ 2*x+1 ∧ y ≤ 50) :
    f.L x y := f.grow _ _ e.1 e.2.1 e.2.2.1 e.2.2.2

theorem cycle (x y z : ℕ) (a : f.L x y) (b : f.L y z) (c : f.L z x) :
    False := lt_irrefl _ (a.trans (b.trans c))

theorem walk (x y z w : ℕ)
    (e : 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ 2 ≤ w ∧ x+z = y+y ∧ y+w = z+z)
    (a : f.L x y) (b : f.L y z) (c : f.L z w) : False := by
  obtain ⟨l,m,r,s,t,u⟩ := e
  exact f.stop _ _ _ _ l m r s t u a b c

end Frame
end Erdos195.Winch
