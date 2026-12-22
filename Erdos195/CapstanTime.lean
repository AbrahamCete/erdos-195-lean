import Erdos195.CapstanCuts
import Erdos195.CapstanBoth

/-!
# The cost of two successive completions on opposite arms

The clock at the origin need not be the first visit. Only the sites
tested below enter the charge, even if the history extends much farther.
-/

namespace Erdos195.Capstan
open Erdos195.RayMerge Erdos195.Beacon Finset

def baseLoss (p : Ranking) (n T : ℕ) : Finset ℕ :=
  (Icc n (6*n)).filter fun u => p u ≤ p 0 ∨ T ≤ p u

def markLoss (p : Ranking) (K T S : ℕ) : Finset ℕ :=
  (Icc (K+1) (162*K)).filter fun f => p (-f) < T ∨ S ≤ p (-f)

def farLoss (p : Ranking) (n S : ℕ) : Finset ℕ :=
  (Icc n (9*n)).filter fun v => p (-v) < S

variable {p : Ranking} {K n T S : ℕ} {d : ℤ}

theorem brace (a : Function.Injective p) (b : FourFree p) (z : 108*K ≤ n)
    (T S : ℕ) : Drive (right p) n K (baseLoss p n T) (markLoss p K T S) (farLoss p n S) := by
  have good (u : ℕ) (l : n ≤ u) (r : u ≤ 6*n) (v : u ∉ baseLoss p n T) :
      p 0 < p u ∧ p u < T := by
    have e : ¬ (p u ≤ p 0 ∨ T ≤ p u) :=
      fun h => v (mem_filter.mpr ⟨mem_Icc.mpr ⟨l,r⟩,h⟩)
    omega
  refine ⟨fun _ _ _ _ => clean b _ _ _ _ (by omega) (by omega),?_,?_⟩
  · intro u l r v h j
    have m := b 0 u (good u l r v).1
    rw [show 2*(u:ℤ)-0 = ((2*u:ℕ):ℤ) by omega,
      show 3*(u:ℤ)-2*0 = ((3*u:ℕ):ℤ) by omega] at m
    exact m h j
  intro u f l r i j v w k
  have t := (good u l r v).2
  have g : ¬ (p (-f) < T ∨ S ≤ p (-f)) :=
    fun h => w (mem_filter.mpr ⟨mem_Icc.mpr ⟨i,j⟩,h⟩)
  have e : S ≤ p (-((u+2*f:ℕ):ℤ)) :=
    le_of_not_gt (fun h => k (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩))
  apply lt_of_le_of_ne (le_of_not_gt _) (a.ne (show (u:ℤ) ≠ ((2*u+f:ℕ):ℤ) by omega))
  intro o
  have m := b ((2*u+f:ℕ):ℤ) u o
  rw [show 2*(u:ℤ)-((2*u+f:ℕ):ℤ) = -f by omega,
    show 3*(u:ℤ)-2*((2*u+f:ℕ):ℤ) = -((u+2*f:ℕ):ℤ) by omega] at m
  exact m (by omega) (by omega)

theorem time (a : Function.Injective p) (b : FourFree p) (z : 108*K ≤ n)
    (T S : ℕ) :
    K ≤ 36*(baseLoss p n T).card + 17*(markLoss p K T S).card + 59*(farLoss p n S).card :=
  (brace a b z T S).price z

theorem grid (a : Function.Injective p) (b : FourFree p) (h : d ≠ 0) (r : ℤ)
    (z : 108*K ≤ n) (T S : ℕ) :
    let q := line p r d
    K ≤ 36*(baseLoss q n T).card + 17*(markLoss q K T S).card + 59*(farLoss q n S).card :=
  time (Beacon.line_inj a h r) (Beacon.line_free b r d) z T S

end Erdos195.Capstan
