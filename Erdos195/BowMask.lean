import Erdos195.BowResidue

/-! # All four words outside a small global ternary mask -/

namespace Erdos195.Bow
open Erdos195.Cable Erdos195.RayMerge Finset

variable {p : Ranking} {k : ℕ} {d : ℤ}

theorem mask (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0)
    (u : 0 < k) (v : k ≤ 2) (j : ℕ) :
    Frugal ((k+1)^j) (k^j) (fun n => Heavy (Word p (z+d*n) d k)) := by
  apply Frugal.global (by positivity)
  intro x
  obtain ⟨s,b,g⟩ := (sites a h (z+d*(x+1)) w u v).cover j
  refine ⟨s,b,fun n r => g n ?_⟩
  rwa [show z+d*(x+1)-d*(↑n+1)=z+d*(x-↑n) by ring]

theorem single (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0)
    {x y : ℤ} (q : ¬Heavy (Word p (z+d*x) d 1))
    (v : ¬Heavy (Word p (z+d*y) d 1)) : x=y := by
  let Z := max x y
  let X := (Z-x).toNat
  let Y := (Z-y).toNat
  have b : Z-X=x := by unfold X Z;omega
  have c : Z-Y=y := by unfold Y Z;omega
  have g := sites a h (z+d*(Z+1)) w (show 0<1 by decide) (by decide)
  have f : X=Y := by
    apply g.unique
    · rwa [show z+d*(Z+1)-d*(↑X+1)=z+d*x by rw [←b];ring]
    rwa [show z+d*(Z+1)-d*(↑Y+1)=z+d*y by rw [←c];ring]
  omega

theorem once (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0)
    (M : ℕ) : Frugal M 1 (fun n => Heavy (Word p (z+d*n) d 1)) := by
  by_cases no : ∃ n : ℤ, ¬Heavy (Word p (z+d*n) d 1)
  · obtain ⟨n,q⟩ := no
    exact ⟨{n%M},by simp,fun x v => by rw [single a h z w v q];simp⟩
  exact ⟨∅,by simp,fun x v => False.elim (no ⟨x,v⟩)⟩

theorem full (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0)
    (j : ℕ) : Frugal (3^j) (2*(1+2^j)) (fun n => Full p (z+d*n) d) := by
  have f (e : ℤ) (v : e ≠ 0) : Frugal (3^j) (1+2^j) (fun n => Twice p (z+e*n) e) :=
    (once a h z v _).both (mask a h z v (by decide : 0<2) (by decide) j)
  rw [two_mul]
  have g := (f d w).both (f _ (neg_ne_zero.mpr w)).mirror
  simpa only [neg_mul_neg,Full] using g

end Erdos195.Bow
