import Erdos195.FerryPair
import Erdos195.BowMark

/-!
# Simultaneous direct arrows, on both arms and at every remote scale

The exceptional anchor can change with the scale. The statement concerns
direct 2+2 demands and retains the spacing of the given pair of anchors.
-/

namespace Erdos195.Ferry
open Erdos195.RayMerge Finset

variable {A B : Ray} {y z N U L : ℕ}

/-- A finite exterior anchor is ready once its reflected site is later
and a reverse shot to that anchor would yield a crossing. -/
def Ready (B A : Ray) (N y : ℕ) : Prop :=
  ∀ x, N ≤ x → B y < B (2*y+x+1) ∧ RayMerge.Demand B A y x

/-- Uniform in the spatial band, not just for an unbounded sequence of bands. -/
theorem ready (a : Function.Injective A) (b : Function.Injective B) (U : ℕ) :
    ∃ L, ∀ N ≥ L, ∀ y ≤ U, Ready B A N y := by
  induction U with
  | zero =>
    obtain ⟨l,g⟩ := Bow.late a b 0
    refine ⟨l,fun N u y e x j => ?_⟩
    obtain ⟨_,r,s⟩ := g (x+y+1) (by omega)
    rw [show 0+(x+y+1) = 2*y+x+1 by omega] at r
    rw [show x+y+1-(0+1) = x by omega] at s
    rw [show y = 0 by omega] at *
    exact ⟨r,s⟩
  | succ k ih =>
    obtain ⟨l,g⟩ := ih
    obtain ⟨m,h⟩ := Bow.late a b (k+1)
    refine ⟨l+m,fun N u y e => ?_⟩
    by_cases v : y ≤ k
    · exact g N (by omega) _ v
    rw [show y=k+1 by omega]
    intro x j
    obtain ⟨_,r,s⟩ := h (x+(k+1)+1) (by omega)
    rw [show k+1+(x+(k+1)+1) = 2*(k+1)+x+1 by omega] at r
    rw [show x+(k+1)+1-(k+1+1) = x by omega] at s
    exact ⟨r,s⟩

theorem pair_push (a : Function.Injective A) (h : NoCross A B) (e : y < z)
    (r : Ready B A N y) (s : Ready B A N z) :
    ∃ x j, (j = y ∨ j = z) ∧ N ≤ x ∧ x+j+1 ≤ 6*(N+z) ∧
      (z-y) ∣ x+j+1 ∧ Push B A j x := by
  obtain ⟨x,j,k,m,d,f,v⟩ := pair a e N
  have g : Ready B A N j := k.elim (fun t => t.symm ▸ r) (fun t => t.symm ▸ s)
  obtain ⟨w,o⟩ := g x m
  refine ⟨x,j,k,m,d,f,w,v.resolve_left ?_⟩
  intro l
  exact noCross_iff.mp h _ _ (l.ahead B).demand o

/-- Each anchor but possibly one has a mixed arrow into the band. -/
def Covers (B A : Ray) (U N : ℕ) : Prop :=
  ∃ bad : ℕ, ∀ j ≤ U, j ≠ bad →
    ∃ x, N ≤ x ∧ x+j+1 ≤ 6*(N+U) ∧ Push B A j x

theorem covers (a : Function.Injective A) (h : NoCross A B) (r : ∀ j ≤ U, Ready B A N j) :
    Covers B A U N := by
  let P (j : ℕ) := ∃ x, N ≤ x ∧ x+j+1 ≤ 6*(N+U) ∧ Push B A j x
  have both (y z : ℕ) (u : y < z) (v : z ≤ U) : P y ∨ P z := by
    obtain ⟨x,j,i,k,m,_,s⟩ := pair_push a h u (r y (by omega)) (r z v)
    rcases i with rfl|rfl
    · exact .inl ⟨x,k,by omega,s⟩
    exact .inr ⟨x,k,by omega,s⟩
  by_cases e : ∀ j ≤ U, P j
  · exact ⟨U+1,fun j g _ => e j g⟩
  push Not at e
  obtain ⟨j,g,o⟩ := e
  refine ⟨j,fun k v w => ?_⟩
  rcases lt_or_gt_of_ne w with t|t
  · exact (both k j t g).resolve_right o
  exact (both j k t v).resolve_left o

/-- A common horizon and a common band in both directions. Neither
clock is required to exclude any internal progressions. -/
theorem both (a : Function.Injective A) (b : Function.Injective B)
    (h : NoCross A B) (U : ℕ) :
    ∃ L, ∀ N ≥ L, Covers B A U N ∧ Covers A B U N := by
  obtain ⟨l,r⟩ := ready a b U
  obtain ⟨m,s⟩ := ready b a U
  exact ⟨max l m,fun N u => ⟨covers a h (r N (by omega)),covers b h.flip (s N (by omega))⟩⟩

end Erdos195.Ferry
