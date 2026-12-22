import Erdos195.BowLattice

/-! # A two-sided progression of anchors with all four harmonic words -/

namespace Erdos195.Bow
open Erdos195.Cable Erdos195.RayMerge Finset

variable {p : Ranking} {x z d : ℤ} {m k : ℕ}

theorem zoom (h : Heavy (Word p x (d*m) k)) (mp : 0 < m) :
    Heavy (Word p x d k) := by
  apply h.zoom mp
  intro t w
  unfold Word at *
  dsimp only at *
  push_cast
  rw [←mul_assoc d,show d*(2*(↑m*↑t))=d*↑m*(2*↑t) by ring,
    show d*(3*(↑m*↑t))=d*↑m*(3*↑t) by ring]
  exact ⟨Nat.mul_pos mp w.1,w.2⟩

def Twice (p : Ranking) (x d : ℤ) := Heavy (Word p x d 1) ∧ Heavy (Word p x d 2)
def Full (p : Ranking) (x d : ℤ) := Twice p x d ∧ Twice p x (-d)

theorem Twice.zoom (h : Twice p x (d*m)) (mp : 0 < m) : Twice p x d :=
  ⟨Bow.zoom h.1 mp,Bow.zoom h.2 mp⟩

theorem Full.zoom (h : Full p x (d*m)) (mp : 0 < m) : Full p x d :=
  ⟨h.1.zoom mp,Twice.zoom (by rw [neg_mul];exact h.2) mp⟩

theorem six (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0) :
    ∃ b : ℤ, ∀ n : ℤ, Twice p (z+d*(b+6*n)) d := by
  obtain ⟨r,f⟩ := lattice a h z w (by decide : 0<1) (by decide)
  let Z := z-d*(r.val+1)
  obtain ⟨s,g⟩ := lattice a h Z (show d*2 ≠ 0 by simp [w])
    (by decide : 0<2) (by decide)
  push_cast at f g
  refine ⟨-(r.val+1:ℤ)-2*(s.val+1),fun n => ⟨?_,?_⟩⟩
  · convert f (3*n-(s.val+1)) using 3
    ring
  apply zoom (m := 2) _ (by decide)
  convert g n using 2;unfold Z;ring

/-- All four exact words occur with divergent harmonic weight at every
anchor in one two-sided progression of relative step 36. -/
theorem square (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0) :
    ∃ b : ℤ, ∀ n : ℤ, Full p (z+d*(b+36*n)) d := by
  obtain ⟨r,f⟩ := six a h z w
  obtain ⟨s,g⟩ := six a h (z+d*r) (show -d*6 ≠ 0 by simp [w])
  refine ⟨r-6*s,fun n => ⟨?_,?_⟩⟩
  · convert f (6*n-s) using 2;ring
  apply Twice.zoom (m := 6) _ (by decide)
  convert g (-n) using 1;ring

end Erdos195.Bow
