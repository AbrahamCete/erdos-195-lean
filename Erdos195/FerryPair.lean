import Erdos195.FerryPeak
import Erdos195.FerryChart

/-!
# A two-anchor test at every scale

No global deadline is built into the test. The arm is sampled on the
exact mesh joining the two exterior anchors.
-/

namespace Erdos195.Ferry
open Erdos195.RayMerge

variable {A B : Ray} {l : Lane} {y z N : ℕ}

theorem Lane.pos_n (c : Lane) : 0 < c.n := by
  have v := c.edge
  by_contra! h
  rw [show c.n = 0 by omega, zero_mul] at v
  omega

/-- Only three sites on A are inspected at a probe. -/
theorem Lane.event (l : Lane) (a : Function.Injective A) :
    ∃ u i, l.n ≤ u ∧ u < 6*l.n ∧ i ≤ 1 ∧
      (Shot A (l.site u) (l.far i) ∨ Turn A (l.site u) (l.far i)) := by
  by_contra! no
  have v : Peaks (l.row A) l.n :=
    ⟨fun u i p q r => l.rise a p (no u i p q r |>.2),
     fun u i p q r => l.stop a p (no u i p q r |>.2) (no u i p q r |>.1)⟩
  exact v.false l.pos_n

/-- No common interleaving required. The only other outcome besides the
two types of direct arrows is an inversion on both arms of the same line. -/
theorem Lane.contact (l : Lane) (a : Function.Injective A) (b : Function.Injective B) :
    ∃ u i, l.n ≤ u ∧ u < 6*l.n ∧ i ≤ 1 ∧
      (Shot A (l.site u) (l.far i) ∨ Push B A (l.far i) (l.site u) ∨
       (Turn A (l.site u) (l.far i) ∧ Turn B (l.far i) (l.site u))) := by
  obtain ⟨u,i,g,t,k,v⟩ := l.event a
  refine ⟨u,i,g,t,k,?_⟩
  rcases v with v|v
  · exact .inl v
  rcases lt_or_gt_of_ne (b.ne (show l.far i ≠ 2*l.far i+l.site u+1 by omega)) with s|s
  · exact .inr (.inl ⟨s,v⟩)
  exact .inr (.inr ⟨v,s⟩)

/-- The arm index x and step x+j+1 both belong to the same explicit
band [N,6(N+z)]. No parity restriction on the two anchors. -/
theorem pair (a : Function.Injective A) (e : y < z) (N : ℕ) :
    ∃ x j, (j = y ∨ j = z) ∧ N ≤ x ∧ x+j+1 ≤ 6*(N+z) ∧
      (z-y) ∣ x+j+1 ∧ (Shot A x j ∨ Turn A x j) := by
  let d := z-y
  have p : 0 < d := by unfold d; omega
  let n := (N+y)/d+1
  have m : N+y+1 ≤ n*d ∧ n*d ≤ N+z := by
    have r := Nat.mod_add_div (N+y) d
    have s := Nat.mod_lt (N+y) p
    have t : d+y = z := by unfold d; omega
    unfold n
    rw [Nat.add_mul,one_mul,Nat.mul_comm]
    omega
  let c : Lane := ⟨y,d,n,p,by omega⟩
  obtain ⟨u,i,h,k,v,f⟩ := c.event a
  have g : (u+i)*d ≤ 6*n*d := Nat.mul_le_mul_right d (by change u < 6*n at k; omega)
  have j : n*d ≤ u*d := Nat.mul_le_mul_right d h
  rw [Nat.mul_assoc,Nat.add_mul] at g
  have s : d+y = z := by unfold d; omega
  refine ⟨c.site u,c.far i,?_,?_,?_,?_,f⟩
  · change y+i*d = y ∨ y+i*d = z
    rcases (show i = 0 ∨ i = 1 by omega) with r|r
    · left; simp [r]
    right; rw [r,one_mul]; omega
  · change N ≤ u*d-(y+1)
    omega
  · change u*d-(y+1)+(y+i*d)+1 ≤ _
    omega
  · change d ∣ u*d-(y+1)+(y+i*d)+1
    exact ⟨u+i,by rw [Nat.mul_add,Nat.mul_comm d u,Nat.mul_comm d i];omega⟩

end Erdos195.Ferry
