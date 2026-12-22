import Erdos195.RayDemands

/-!
# An interval separating opposite mixed demands cannot cover a whole band

Coordinates on the test ray are translated to put the dividing point
between the two lists of exterior anchors at zero. A shot to offset −e
uses u, 2u−e, 3u−2e; the opposing first comparison at offset f uses
u, 2u+f. Their spatial offsets are *disjoint*. Only two short strides
within the test ray are required to avoid increasing fours.
-/

namespace Erdos195.Shuttle
open Erdos195.RayMerge

/-- Absence of the two kinds of witnesses on the same input strip. -/
structure Strip (q : Ray) (n : ℕ) : Prop where
  size : 100 ≤ n
  rise : ∀ u f, n ≤ u → u ≤ 6*n → f ≤ 72 → q u < q (2*u+f)
  quiet : ∀ u e, n ≤ u → u ≤ 6*n → 1 ≤ e → e ≤ 12 →
    q u < q (2*u-e) → q (2*u-e) < q (3*u-2*e) → False

/-- A downward edge somewhere among the three edges of this row.
The weak version will also work with ties. -/
def Stops (q : Ray) (x g : ℕ) : Prop :=
  ∃ s, x ≤ s ∧ s ≤ x+2*g ∧ (s = x ∨ s = x+g ∨ s = x+2*g) ∧ q (s+g) ≤ q s

def Checks (q : Ray) (n : ℕ) : Prop :=
  ∀ x g, 2*n ≤ x → x ≤ 9*n → (g = 2 ∨ g = 12) → Stops q x g

variable {q : Ray} {n y t s m g : ℕ}

theorem stops (x g : ℕ) (c : q x < q (x+g) → q (x+g) < q (x+g+g) →
    q (x+g+g) < q (x+g+g+g) → False) : Stops q x g := by
  by_cases a : q x < q (x+g)
  · by_cases b : q (x+g) < q (x+g+g)
    · have h := c a b
      exact ⟨x+g+g,by omega,by omega,by omega,le_of_not_gt h⟩
    exact ⟨x+g,by omega,by omega,by omega,le_of_not_gt b⟩
  exact ⟨x,le_rfl,by omega,.inl rfl,le_of_not_gt a⟩

/-- For a stopped edge s → s+g, pull an entire range of ranks back
from near 3s/2. Write u = 2s−m and e = 3s−2m. An earlier u gives
a shot; a later u makes the edge rise by using the shift f = g−e. -/
theorem Strip.pull (h : Strip q n) (lo : 2*n ≤ s) (hi : s ≤ 9*n)
    (stop : q (s+g) ≤ q s) (w : g ≤ 72)
    (a : 2*m+1 ≤ 3*s) (b : 3*s ≤ 2*m+12) (c : 3*s ≤ 2*m+g) :
    q m ≤ q s := by
  have hn := h.size
  let u := 2*s-m
  let e := 3*s-2*m
  have i : n ≤ u := by unfold u; omega
  have j : u ≤ 6*n := by unfold u; omega
  have f := h.rise u (g-e) i j (by omega)
  rw [show 2*u+(g-e) = s+g by unfold u e; omega] at f
  have r := h.quiet u e i j (by unfold e; omega) (by unfold e; omega)
  rw [show 2*u-e = s by unfold u e; omega, show 3*u-2*e = m by unfold u e; omega] at r
  exact le_of_not_gt (r (f.trans_le stop))

/-- If y is the chosen rank, a whole interval above 2y has even
higher rank. A row of stride two transfers that fact to one of three
odd sites just above 4y/3. The starting odd site is adjustable. -/
theorem Strip.first (h : Strip q n) (p : Checks q n) (l : 3*n ≤ y) (r : y ≤ 6*n)
    (o : t % 2 = 1) (a : 4*y+1 ≤ 3*t) (b : 3*t ≤ 4*y+133) :
    ∃ z, t ≤ z ∧ z ≤ t+4 ∧ q y < q z := by
  have hn := h.size
  obtain ⟨z,u,v,i,d⟩ := p t 2 (by omega) (by omega) (.inl rfl)
  have zodd : z % 2 = 1 := by omega
  let m := (3*z-1)/2
  have j : 2*m+1 = 3*z := by unfold m; omega
  have e := h.pull (m := m) (by omega) (by omega) d (by decide) j.le (by omega) (by omega)
  have f := h.rise y (m-2*y) (by omega) r (by omega)
  rw [show 2*y+(m-2*y) = m by omega] at f
  exact ⟨z,u,v,f.trans_le e⟩

/-- Choose a stopped edge of stride twelve near 8y/9. Its available
targets contain a full one of the three-site rows from the first pull. -/
theorem Strip.second (h : Strip q n) (p : Checks q n) (l : 3*n ≤ y) (r : y ≤ 6*n) :
    ∃ s, 8*y/9+6 ≤ s ∧ s ≤ 8*y/9+30 ∧ q y < q s := by
  have hn := h.size
  obtain ⟨s,u,v,_,d⟩ := p (8*y/9+6) 12 (by omega) (by omega) (.inr rfl)
  let t := 2*((3*s-11)/4)+1
  have bounds : 3*s ≤ 2*t+12 ∧ 2*t+9 ≤ 3*s := by unfold t; omega
  obtain ⟨m,a,b,e⟩ := h.first p l r (show t%2 = 1 by unfold t; omega) (by omega) (by omega)
  have g := h.pull (m := m) (by omega) (by omega) d (by decide) (by omega) (by omega) (by omega)
  exact ⟨s,u,by omega,e.trans_le g⟩

/-- No spatial order or boundary condition, including at the origin,
is imposed. Only the two mixed tests and the indicated short rows enter. -/
theorem Strip.false (h : Strip q n) (p : Checks q n) : False := by
  have hn := h.size
  have v : (Finset.Icc (3*n) (6*n)).Nonempty := ⟨3*n, Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨y, i, cap⟩ := Finset.exists_max_image _ q v
  obtain ⟨l,r⟩ := Finset.mem_Icc.mp i
  by_cases a : y ≤ 4*n
  · obtain ⟨z,u,w,g⟩ := h.first p l r (show (2*(2*y/3)+3)%2 = 1 by omega)
      (by omega) (by omega)
    exact g.not_ge (cap z (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
  obtain ⟨z,u,w,g⟩ := h.second p l r
  exact g.not_ge (cap z (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))

end Erdos195.Shuttle
