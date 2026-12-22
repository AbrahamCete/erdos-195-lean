import Erdos195.CablePorous

/-! # Reading a fixed exterior predecessor on a NoCross pair -/

namespace Erdos195.Bow
open Erdos195.Cable Erdos195.RayMerge Finset

variable {A B : Ray} {k y t : ℕ}

/-- A peak (k = 1) or valley (k = 2) at the middle site on A of
the progression starting at -1-y. The valley sends a direct 2+2 arrow. -/
def Mark (A B : Ray) (k y t : ℕ) :=
  let x := t-(y+1)
  y+1 < t ∧ B y < B (y+t) ∧ RayMerge.Demand B A y x ∧
  if k = 1 then
    A x < A (x+t) ∧ A (x+2*t) < A (x+t)
  else
    A (x+t) < A x ∧ A (x+t) < A (x+2*t) ∧ Ahead B A y x

/-- The reverse implication to each sufficiently distant point is already present. -/
theorem late (a : Function.Injective A) (b : Function.Injective B) (y : ℕ) :
    ∃ L, ∀ t : ℕ, L ≤ t → y+1 < t ∧ B y < B (y+t) ∧ RayMerge.Demand B A y (t-(y+1)) := by
  obtain ⟨x,_,u⟩ := outgoing b y 0
  have g := a.tendsto_cofinite
  have f := b.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at g f
  obtain ⟨N,r⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp g (A x))
  obtain ⟨M,q⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp f (B y+1))
  exact ⟨y+N+M+2,fun t h => ⟨by omega,q _ (by omega),
    (u A).demand.mono le_rfl (r _ (by omega))⟩⟩

theorem read (a : Function.Injective A) (h : NoCross A B)
    (l : y+1 < t) (u : B y < B (y+t)) (w : RayMerge.Demand B A y (t-(y+1)))
    (p : 0 < k) (v : k ≤ 2) (e : Edge A k (y+1) t) : Mark A B k y t := by
  let x := t-(y+1)
  have f : ¬ Ahead A B x y := fun q => noCross_iff.mp h _ _ q.demand w
  have step : x+y+1=t := by unfold x;omega
  have g : ¬(A x < A (x+t) ∧ A (x+t) < A (x+2*t)) := by
    intro q
    apply f
    unfold Ahead
    dsimp only
    rw [step]
    exact Or.inl q
  refine ⟨l,u,w,?_⟩
  have d := e.2
  interval_cases k
  · rw [show 1*t-(y+1)=x by omega,show (1+1)*t-(y+1)=x+t by omega] at d
    exact ⟨d,lt_of_le_of_ne (le_of_not_gt fun q => g ⟨d,q⟩) (a.ne (by omega))⟩
  rw [show 2*t-(y+1)=x+t by omega,show (2+1)*t-(y+1)=x+2*t by omega] at d
  have back : A (x+t)<A x :=
    lt_of_le_of_ne (le_of_not_gt fun q => g ⟨q,d⟩) (a.ne (by omega))
  change A (x+t)<A x ∧ A (x+t)<A (x+2*t) ∧ Ahead B A y x
  refine ⟨back,d,?_⟩
  unfold Ahead
  dsimp only
  rw [show y+x+1=t by omega]
  exact Or.inr (Or.inl ⟨u,back⟩)

end Erdos195.Bow
