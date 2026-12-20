import Erdos195.ArmFrame

/-!
# A two-parameter grid of forced inversions

At zero slack the grid is a single certificate. Increasing the arm
length by eight gives one extra row *and* one extra column.
-/

namespace Erdos195.Arm

def tip (t j : ℤ) := gate t j-2*threshold t j

def half (t j : ℤ) := (tip t j)/2-((tip t j)/2-j)%2

/-- Perturbing the five landmarks in a correlated fashion preserves
all four endpoint parities as well as the tight boundary inequalities. -/
def grid (t j i h : ℤ) (a : Fin 6) : ℤ × ℤ := tail (head (1+j+2*i)
    (gate t j+4*i+6*h) (threshold t j+4*i+4*h)
    (tip t j-4*i-2*h) (half t j-2*i-2*h) a)

variable {R : RelationZ} {t b k j i h i' h' : ℤ}

private theorem half_spec (t : ℤ) (hj : 0 ≤ j) (hj' : j ≤ 1) :
    2*half t j ≤ tip t j ∧ tip t j ≤ 2*half t j+3 ∧ (half t j)%2 = j := by
  unfold half; omega

theorem Frame.grid_flip (f : Frame R t b) (hj : 0 ≤ j) (hj' : j ≤ 1)
    (ht : 180*(k+1) ≤ t) (hb : threshold t j+8*k ≤ b)
    (hi : 0 ≤ i) (hi' : i ≤ k) (hh : 0 ≤ h) (hh' : h ≤ k) :
    ∃ a : Fin 6, Flip R t j k (grid t j i h a).1 (grid t j i h a).2 := by
  obtain ⟨hl,hu,hv⟩ := gate_spec (t := t) hj hj'
  obtain ⟨ha,hc,hd⟩ := threshold_spec t j
  obtain ⟨hx,hy,hz⟩ := half_spec t hj hj'
  have eq : tip t j = gate t j-2*threshold t j := rfl
  unfold grid
  apply f.reverse
  · clear hv hd hz
    constructor <;> omega
  · clear * - hv hd hz i h
    constructor <;> omega

/-- Only one arm of length about t/3 is chronologically constrained.
The inversion produced in Y has gap at least t/2−11. -/
theorem Frame.sharp_upper (f : Frame R t b) (hj : 0 ≤ j) (hj' : j ≤ 1)
    (ht : 180 ≤ t) (hb : threshold t j ≤ b) :
    ∃ c d, Flip R t j 0 c d := by
  obtain ⟨_,ha⟩ := f.grid_flip (k := 0) hj hj' (by omega) (by omega)
    le_rfl le_rfl le_rfl le_rfl
  exact ⟨_,_,ha⟩

private theorem eq_tail {a b : ℤ × ℤ} (e : tail a = tail b) : a = b := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj e
  exact Prod.ext (by omega) (by omega)

theorem grid_unique {a : Fin 6} (e : grid t j i h a = grid t j i' h' a) : i = i' ∧ h = h' := by
  have P := eq_tail e
  clear e
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5)
    with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [head,Prod.mk.injEq] at P <;> omega

theorem grid_column {a : Fin 6}
    (e : (grid t j i h a).1 = (grid t j i h' a).1 ∨
      (grid t j i h a).2 = (grid t j i h' a).2) : h = h' := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5)
    with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [grid,head,tail] at e <;> omega

end Erdos195.Arm
