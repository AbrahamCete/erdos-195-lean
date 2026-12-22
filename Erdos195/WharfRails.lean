import Erdos195.WharfOrderType

/-! # Recording the six sites and the signed step of a cell -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {p : Ranking} {D : Finset ℤ} {s t X Y : Finset ℕ}
    {z e : ℤ} {x y k n l m : ℕ} {b : Bool}

def gap (a : ℤ × ℤ) := a.2-a.1
def rail (a : ℤ × ℤ) (i : ℕ) := a.1 - gap a + i*gap a
def reverseRail (a : ℤ × ℤ) (i : ℕ) := a.1 - 2*gap a - i*gap a

def Six (a : ℤ × ℤ) (u : ℤ) :=
  ∃ i : ℕ, i ≤ 2 ∧ (u = rail a i ∨ u = reverseRail a i)

def rad (x y i : ℕ) := x+i*stride x y

theorem gap_lift (z e : ℤ) (b : Bool) (x y : ℕ) :
    gap (lift z e b (x,y)) = axis e b * stride x y := by
  cases b <;> simp [gap,lift,axis,endpoints,site,stride] <;> ring

theorem cover_lift {u : ℤ} (h : Six (lift z e b (x,y)) u) :
    ∃ i : ℕ, i ≤ 2 ∧ (u = z+e*rad x y i ∨ u = z-e+(-e)*rad y x i) := by
  obtain ⟨i,l,a⟩ := h
  refine ⟨i,l,?_⟩
  rcases a with rfl|rfl <;> cases b
  · left
    rw [rail,gap_lift]
    simp [lift,pole,axis,endpoints,site,rad,stride]
    ring
  · right
    rw [rail,gap_lift]
    simp [lift,pole,axis,endpoints,site,rad,stride]
    ring
  · right
    rw [reverseRail,gap_lift]
    simp [lift,pole,axis,endpoints,site,rad,stride]
    ring
  · left
    rw [reverseRail,gap_lift]
    simp [lift,pole,axis,endpoints,site,rad,stride]
    ring

theorem directions {i j : ℕ} (a : e = 1 ∨ e = -1) :
    z+e*i ≠ z-e+(-e)*j := by
  rcases a with rfl|rfl <;> omega

end Erdos195.Wharf
