import Erdos195.FerryChart

/-!
# A joint renewal test on a signed lattice

The sites −1,0,1 are in an old prefix. A longer old triple of one of
a few permitted widths would renew the test; its absence forces *both*
kinds of fresh comparison. There is no four-avoidance hypothesis here.

The comparison proofs use an extra index 64 for the cut, not a
lattice point. No other index outside [−54,54] is used.
-/

namespace Erdos195.Sprocket

abbrev Width (t h : ℤ) :=
  2 ≤ h ∧ h.natAbs ∣ 5040 ∧ t.natAbs ≤ 2*(h.natAbs-1) ∧
    (t-h).natAbs ≤ 54 ∧ t.natAbs ≤ 54 ∧ (t+h).natAbs ≤ 54

abbrev Quad (a b c d : ℤ) (r : ℕ) :=
  a.natAbs ≤ r ∧ b.natAbs ≤ r ∧ c.natAbs ≤ r ∧ d.natAbs ≤ r ∧
    b-a = c-b ∧ c-b = d-c ∧ a ≠ b

abbrev Front (a b c d : ℤ) :=
  Quad a b c d 20 ∧ (b-a).natAbs ≤ 8

abbrev Back (a b c d : ℤ) :=
  Quad a b c d 29 ∧ a % 2 = 1 ∧ (b-a).natAbs ∈ [2,4,6,8,12,16]

structure Frame where
  q : ℤ → ℕ
  inj : Function.Injective q
  seed : ∀ i : ℤ, i.natAbs ≤ 1 → q i < q 64
  wider : ∀ t h, Width t h → q (t-h) < q 64 → q t < q 64 → q (t+h) < q 64 → False

namespace Frame

variable (f : Frame)

def L (x y : ℤ) := f.q x < f.q y

theorem rev {x y : ℤ} (e : x ≠ y) (h : f.L y x → False) : f.L x y :=
  lt_of_le_of_ne (le_of_not_gt h) (f.inj.ne e)

theorem cycle (x y z : ℤ) (a : f.L x y) (b : f.L y z) (c : f.L z x) :
    False := lt_irrefl _ (a.trans (b.trans c))

theorem old (i : ℤ) (l : i.natAbs ≤ 1) : f.L i 64 := f.seed i l

theorem wide (s t u h : ℤ) (e : Width t h ∧ s = t-h ∧ u = t+h) :
    f.L s 64 → f.L t 64 → f.L u 64 → False := by
  obtain ⟨l,rfl,rfl⟩ := e
  exact f.wider t h l

def NoFront : Prop :=
  ∀ a b c d, Front a b c d → f.L a c → f.L b c → f.L 64 c → f.L c d → False

def NoBack : Prop :=
  ∀ a b c d, Back a b c d → f.L a b → f.L b c → f.L 64 d → f.L b d → False

end Frame
end Erdos195.Sprocket
