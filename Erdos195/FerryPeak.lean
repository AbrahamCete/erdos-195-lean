import Erdos195.RayDemands

/-!
# Two neighbouring offsets cannot both give peaks on a whole band

At a peak the middle site is later than either endpoint. At the two
offsets together, every integer u has edges to later sites 2u and 2u+1,
and the site v is later than ceil(3v/2).
These edges alone cannot be ranked, even on a short finite interval.
No exclusion of internal arithmetic progressions is needed.
-/

namespace Erdos195.Ferry
open Erdos195.RayMerge Finset

/-- Only probes based at u in [n,6n) are assumed. -/
structure Peaks (q : Ray) (n : ℕ) : Prop where
  up : ∀ u i, n ≤ u → u < 6*n → i ≤ 1 → q u < q (2*u+i)
  down : ∀ u i, n ≤ u → u < 6*n → i ≤ 1 → q (3*u+2*i) < q (2*u+i)

variable {q : Ray} {n y : ℕ}

/-- The missing class of the downward map is 1 mod 3. -/
theorem Peaks.pull (h : Peaks q n) (a : 3*n ≤ y) (b : y < 18*n)
    (c : y % 3 ≠ 1) : q y < q (2*y/3) := by
  have v := h.down (y/3) (y%3/2) (by omega) (by omega) (by omega)
  rwa [show 3*(y/3)+2*(y%3/2) = y by omega,
    show 2*(y/3)+y%3/2 = 2*y/3 by omega] at v

/-- In the low part of the window, double and pull once. In the high
part, pull directly or double and pull twice. There are no rounding
losses at the switch between the two procedures. -/
theorem Peaks.jump (h : Peaks q n) (a : 3*n ≤ y) (b : y < 6*n) :
    ∃ z, 3*n ≤ z ∧ z < 6*n ∧ q y < q z := by
  have step (i : ℕ) (u : i ≤ 1) (v : (2*y+i)%3 ≠ 1) :
      q y < q (2*(2*y+i)/3) :=
    (h.up y i (by omega) b u).trans (h.pull (by omega) (by omega) v)
  by_cases l : 2*y < 9*n
  · have c : ∃ i : ℕ, i ≤ 1 ∧ (2*y+i)%3 ≠ 1 ∧ 2*y+i < 9*n := by
      by_cases v : (2*y+0)%3 = 1
      · exact ⟨1,by omega,by omega,by omega⟩
      exact ⟨0,by omega,v,by omega⟩
    obtain ⟨i,u,v,w⟩ := c
    exact ⟨_,by omega,by omega,step i u v⟩
  by_cases e : y%3 ≠ 1
  · exact ⟨_,by omega,by omega,h.pull a (by omega) e⟩
  have c : ∃ i : ℕ, i ≤ 1 ∧ (2*y+i)%3 ≠ 1 ∧ (2*(2*y+i)/3)%3 ≠ 1 := by
    by_cases v : (2*(2*y+0)/3)%3 = 1
    · exact ⟨1,by omega,by omega,by omega⟩
    exact ⟨0,by omega,by omega,v⟩
  obtain ⟨i,u,v,w⟩ := c
  have r := (step i u v).trans (h.pull (by omega) (by omega) w)
  exact ⟨_,by omega,by omega,r⟩

theorem Peaks.false (h : Peaks q n) (p : 0 < n) : False := by
  have m : (Ico (3*n) (6*n)).Nonempty := ⟨3*n,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨y,g,l⟩ := exists_max_image _ q m
  obtain ⟨z,a,b,c⟩ := h.jump (mem_Ico.mp g).1 (mem_Ico.mp g).2
  exact c.not_ge (l z (mem_Ico.mpr ⟨a,b⟩))

end Erdos195.Ferry
