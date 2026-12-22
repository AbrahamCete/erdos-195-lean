import Erdos195.SprocketMesh
import Erdos195.WinchMass

/-!
# Recovering the renewal label from the fresh edge alone

The first two clocks do not enter the decoding. The oriented last
two sites specify all four sites, and the step with the residue
recovers a unique ticket of the two-way mixed-demand board.
-/

namespace Erdos195.Sprocket
open Beacon Winch

abbrev Edge := ℤ × ℤ

/-- The order on the four sites ending in this edge is 2134. -/
def Up (p : Ranking) (T : ℕ) (e : Edge) : Prop :=
  p (2*e.1-e.2) < p (3*e.1-2*e.2) ∧ p (3*e.1-2*e.2) < p e.1 ∧
  p e.1 < p e.2 ∧ T < p e.1

/-- The order on the four sites ending in this edge is 1243. -/
def Down (p : Ranking) (T : ℕ) (e : Edge) : Prop :=
  p (3*e.1-2*e.2) < p (2*e.1-e.2) ∧ p (2*e.1-e.2) < p e.2 ∧
  p e.2 < p e.1 ∧ T < p e.2

def step (e : Edge) := (e.2-e.1).natAbs

def edge (y : ℤ) (d : ℕ) (i j : ℤ) : Edge := (d*i+y,d*j+y)

structure Tag (g r : ℕ) (e : Edge) : Prop where
  step : Track g (Sprocket.step e)
  point : (g : ℤ) ∣ e.1-(-1-r)

variable {g r d m n k : ℕ} {y a b c w : ℤ} {p : Ranking} {T : ℕ} {e : Edge}

theorem residue_unique {x : ℤ} (a : (g : ℤ) ∣ x-(-1-r)) (b : (g : ℤ) ∣ x-(-1-n))
    (l : r < g) (f : n < g) : r = n := by
  have q := Int.dvd_sub a b
  rw [show x-(-1-r)-(x-(-1-n)) = (r:ℤ)-n by omega] at q
  rcases le_total n r with a|a
  · have h : g ∣ r-n :=
    Int.natCast_dvd_natCast.mp (by rwa [Nat.cast_sub a])
    by_contra z
    have := Nat.le_of_dvd (by omega : 0 < r-n) h
    omega
  have h : g ∣ n-r :=
    Int.natCast_dvd_natCast.mp (by
    rw [Nat.cast_sub a,← neg_sub]
    exact Int.dvd_neg.mpr q)
  by_contra z
  have := Nat.le_of_dvd (by omega : 0 < n-r) h
  omega

theorem Tag.unique (u : Tag g r e) (v : Tag m n e)
    (i : g.Coprime (Nat.factorial 26)) (j : m.Coprime (Nat.factorial 26))
    (l : r < g) (f : n < m) : g = m ∧ r = n := by
  have t := u.step.route.unique v.step.route i j
  subst m
  exact ⟨rfl,residue_unique u.point v.point l f⟩

theorem measure (y : ℤ) (d : ℕ) (i j : ℤ) : step (edge y d i j) = d*(j-i).natAbs := by
  change (((d:ℤ)*j+y)-(d*i+y)).natAbs = _
  rw [add_sub_add_right_eq_sub,← mul_sub,Int.natAbs_mul,Int.natAbs_natCast]

theorem Site.tag (s : Site (-1-r) g y d) (i j : ℤ) (h : (j-i).natAbs ∣ 5040) :
    Tag g r (edge y d i j) :=
  ⟨by rw [measure]; exact s.track.advance h,s.translate i⟩

theorem coordinates (u : Quad a b c w k) (y : ℤ) (d : ℕ) :
    let e := edge y d c w
    3*e.1-2*e.2 = d*a+y ∧ 2*e.1-e.2 = d*b+y := by
  have ⟨_,_,_,_,i,j,_⟩ := u
  rw [show a = 3*c-2*w by omega,show b = 2*c-w by omega]
  dsimp [edge]
  constructor <;> ring

/-- Both edges use one and the same old triple. The step of the
down-edge is even in mesh units and both of its sites are odd. -/
def Joint (p : Ranking) (T g r : ℕ) (u v : Edge) : Prop :=
  ∃ y d, Site (-1-r) g y d ∧ Peak (line p y d) T ∧
    (∃ a b c w, Front a b c w ∧ u = edge y d c w) ∧
    (∃ a b c w, Back a b c w ∧ v = edge y d c w)

theorem fresh (a : Function.Injective p) (f : FourFree p) (h : 0 < g)
    (z : Seed p T (-1-r) g) :
    ∃ u v, Tag g r u ∧ Tag g r v ∧ Up p T u ∧ Down p T v ∧ Joint p T g r u v := by
  obtain ⟨y,d,s,k,⟨a,b,c,w,t,u,v,l,o⟩,⟨i,j,m,n,x,q,e,h',z'⟩⟩ := pair a f h z
  have A := coordinates t.1 y d
  have B := coordinates x.1 y d
  refine ⟨edge y d c w,edge y d m n,s.tag c w ?_,s.tag m n ?_,?_,?_,
    y,d,s,k,⟨a,b,c,w,t,rfl⟩,⟨i,j,m,n,x,rfl⟩⟩
  · have ⟨⟨_,_,_,_,a',b',c'⟩,l'⟩ := t
    have h : (w-c).natAbs ∈ [1,2,3,4,5,6,7,8] := by simp; omega
    exact (show ∀ x ∈ [1,2,3,4,5,6,7,8], x ∣ (5040:ℕ) by decide) _ h
  · have ⟨⟨_,_,_,_,a',b',_⟩,_,l'⟩ := x
    rw [← b',← a']
    exact (show ∀ x ∈ [2,4,6,8,12,16], x ∣ (5040:ℕ) by decide) _ l'
  · unfold Up
    rw [A.1,A.2]
    exact ⟨u,v,l,o⟩
  unfold Down
  rw [B.1,B.2]
  exact ⟨q,e,h',z'⟩

end Erdos195.Sprocket
