import Erdos195.WinchBraid

/-!
# Convert a lead on a two-anchor fence into a literal crossing

Only the ranks at the tested targets and the two anchors enter this
test; a separate outgoing demand may be used for each one.
-/

namespace Erdos195.Winch
open Erdos195.RayMerge Erdos195.Ferry

variable {B A : Ray} {z g T y d : ℕ}

theorem Fence.rectangle (e : Fence B z g T y d)
    (a : Function.Injective A) (c : Clean A)
    (lead : ∀ t i, Test t i → Demand A B (e.span.lane.site t) (e.span.lane.far i)) :
    ∃ x x' j j', A x ≤ A x' ∧ B j ≤ B j' ∧ Ahead A B x' j ∧ Ahead B A j' x ∧
      (j' = y ∨ j' = y+d) ∧ B j' ≤ T ∧ T < B (2*j'+x+1) := by
  obtain ⟨t,i,v,h⟩ := e.span.rupture a c
  obtain ⟨m,_,_,_,s,n,q⟩ := e.span.sites v
  obtain ⟨x',j',r,p,w⟩ := lead t i v
  let j := e.span.lane.far i
  let x := e.span.lane.site t
  change j = y ∨ j = y+d at m
  have b : B j ≤ T := m.elim (fun h => h.symm ▸ e.inner) (fun h => h.symm ▸ e.outer)
  have f : T < B (2*j+x+1) := by
    refine e.bare _ s n ?_
    have k : d ∣ j-y := by
      rcases m with o|o <;> simp [o]
    change d ∣ x+j+1 at q
    rw [show 2*j+x+1-y = x+j+1+(j-y) by omega]
    exact Nat.dvd_add q k
  exact ⟨x,x',j',j,r,p,w,Push.ahead ⟨b.trans_lt f,h⟩,m,b,f⟩

/-- Only one residue class on each arm is tested. -/
theorem rectangle (a : Function.Injective A) (b : Function.Injective B)
    (c : Clean A) (p : Span z g) (i : B z ≤ T) (j : B (z+g) ≤ T)
    (lead : ∀ u v, z ≤ v → g ∣ v-z → g ∣ u+v+1 → B v ≤ T → T < B (2*v+u+1) →
      3*(v+1) ≤ 7*u → u ≤ 624*(v+1) → Demand A B u v) :
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x ∧
      Hook B A z g T y' x := by
  obtain ⟨v,u,h⟩ := contact a b c p i j
  obtain ⟨x',y,r,s,t⟩ := lead u v h.start h.track h.mesh h.old h.fresh h.lower h.upper
  exact ⟨u,x',y,v,r,s,t,h.ahead,h⟩

theorem path {R : ℕ → ℕ → Prop} (h : RayMerge.Path A B R)
    (a : Function.Injective A) (b : Function.Injective B) (c : Clean A)
    (p : Span z g) (i : B z ≤ T) (j : B (z+g) ≤ T) :
    ∃ v u, Hook B A z g T v u ∧ ¬R u v := by
  obtain ⟨v,u,e⟩ := contact a b c p i j
  exact ⟨v,u,e,h.no e.ahead⟩

/-- In a four-free order a lead reaching the whole indicated angular
sector on either side is impossible, even on a single residue pair. -/
theorem signed {p : Ranking} (a : Function.Injective p) (b : FourFree p)
    (q : Span z g) (i : left p z ≤ T) (j : left p (z+g) ≤ T) :
    ∃ v u, Hook (left p) (right p) z g T v u ∧ left p v < right p u := by
  obtain ⟨c,_,_,w⟩ := (split_iff a).mp b
  obtain ⟨v,u,h⟩ := contact (right_inj a) (left_inj a) c q i j
  exact ⟨v,u,h,w v u h.ahead⟩

end Erdos195.Winch
