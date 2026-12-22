import Erdos195.FerryChart

/-!
# An inverse peak test with a parity return

Fix a scale N and anchors j < N. A fault is indexed by the middle
site of a failed peak; we count distinct sites, not proof witnesses.
If y is not a fault for j, both inverse moves are earlier:
  (y-j-1)/2  ←  y  →  (3y+j+1)/2.
One auxiliary anchor of the other parity makes it possible to
return to a common parity and a bounded spatial interval.
-/

namespace Erdos195.Trawl
open Erdos195.RayMerge Erdos195.Ferry Finset

/-- All direct test sites at the given anchor. -/
noncomputable def sites (q : Ray) (N j : ℕ) : Finset ℕ := by
  classical
  exact (Icc N (640*N)).filter fun x => x+j+1 ≤ 640*N ∧ (Shot q x j ∨ Turn q x j)

/-- Corresponding middle sites. -/
noncomputable def faults (q : Ray) (N j : ℕ) : Finset ℕ :=
  (sites q N j).image fun x => 2*x+j+1

variable {q : Ray} {N j l y m x : ℕ}

theorem mem_sites :
    x ∈ sites q N j ↔ N ≤ x ∧ x+j+1 ≤ 640*N ∧ (Shot q x j ∨ Turn q x j) := by
  classical
  simp only [sites,mem_filter,mem_Icc]
  grind

theorem faults_card : (faults q N j).card = (sites q N j).card := by
  apply card_image_of_injective
  intro x z h
  dsimp at h
  omega

def Port (N j y : ℕ) : Prop :=
  16*N ≤ y ∧ y ≤ 800*N ∧ (y+j+1)%2 = 0

def Gate (N j y : ℕ) : Prop :=
  3*N ≤ y ∧ y ≤ 1202*N ∧ (y+j+1)%2 = 0

theorem Port.gate (w : Port N j y) : Gate N j y := by
  unfold Port at w
  unfold Gate
  omega

def lo (j y : ℕ) : ℕ := (y-j-1)/2
def hi (j y : ℕ) : ℕ := (3*y+j+1)/2

theorem moves (a : Function.Injective q) (b : j < N) (g : Gate N j y)
    (h : y ∉ faults q N j) :
    q (lo j y) < q y ∧ q (hi j y) < q y := by
  unfold Gate at g
  have e : y = 2*lo j y+j+1 := by unfold lo; omega
  have f : hi j y = 3*lo j y+2*j+2 := by unfold hi lo; omega
  have no : ¬ (Shot q (lo j y) j ∨ Turn q (lo j y) j) := by
    intro bad
    exact h (mem_image.mpr ⟨_,mem_sites.mpr ⟨by omega,by omega,bad⟩,e.symm⟩)
  unfold Turn Shot at no
  rw [← e,← f] at no
  have l := a.ne (show lo j y ≠ y by omega)
  have r := a.ne (show hi j y ≠ y by omega)
  omega

/-- Sources that one heavy-anchor fault can spoil (at most two). -/
def roots (j l m : ℕ) : Finset ℕ := {m, (4*m+3*(j+1)-2*(l+1))/3}

/-- Heavy anchors that one auxiliary fault can spoil at y (at most four). -/
def branches (y l m : ℕ) : Finset ℕ :=
  {2*m-3*y-1, y-2*m-1, (4*m-9*y-2*(l+1))/3-1, y-4*m-2*(l+1)-1}

/-- Heavy anchors that can lead from y to v (at most eight). -/
def leads (y l v : ℕ) : Finset ℕ :=
  {2*v-3*y-1, (4*v-9*y-2*(l+1))/3-1, (8*v-27*y-10*(l+1))/9-1,
   (9*y+6*(l+1)-8*v)/5-1, y-2*v-1, y-4*v-2*(l+1)-1, y-8*v-6*(l+1)-1,
   4*v+2*(l+1)-3*y-1}

variable (q N j l y) in
/-- This particular return path can be tried without a charged fault. -/
structure Clear : Prop where
  main : ∀ m ∈ faults q N j, y ∉ roots j l m
  aux : ∀ m ∈ faults q N l, j ∉ branches y l m

theorem Clear.first (h : Clear q N j l y) : y ∉ faults q N j :=
  fun f => h.main y f (by simp [roots])

theorem Clear.other (h : Clear q N j l y) (e : 4*m + 3*(j+1) = 3*y + 2*(l+1)) :
    m ∉ faults q N j := by
  intro f
  apply h.main _ f
  simp only [roots,mem_insert,mem_singleton]
  omega

theorem Clear.light (h : Clear q N j l y)
    (e : 2*m = 3*y+(j+1) ∨ 2*m+(j+1) = y ∨
      4*m = 9*y+3*(j+1)+2*(l+1) ∨ 4*m+(j+1)+2*(l+1) = y) :
    m ∉ faults q N l := by
  intro f
  apply h.aux _ f
  simp only [branches,mem_insert,mem_singleton]
  rcases e with e|e|e|e
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl (by omega)))
  exact .inr (.inr (.inr (by omega)))

/-- A return to a site in the same parity band, at an earlier time. -/
def Return (q : Ray) (N j l y : ℕ) : Prop :=
  ∃ v, Port N j v ∧ q v < q y ∧ j ∈ leads y l v

end Erdos195.Trawl
