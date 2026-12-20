import Erdos195.CornerBook

/-! # Kernel checking the finite part of the corner construction -/

namespace Erdos195.Corner.Build

def levels : List ℕ := [0,1,2,3]

def flag (u : ℤ) (p : Point) (j : ℕ) := key (low u) (coord p u) j

abbrev Fixed (u : ℤ) (p : Point) (s : ℤ) :=
  pole u (coord p u) = p ∧ p.1%2 = s

abbrev Before (u : ℤ) (p q : Point) (j : ℕ) :=
  (∀ i ∈ levels, i < j → flag u p i = flag u q i) ∧ flag u p j < flag u q j

/-- Either a comparison is settled by level three, or the two
points are tied there and one has an extreme tail. -/
abbrev Wins (u : ℤ) (p q : Point) :=
  (∃ j ∈ levels, Before u p q j) ∨
    (∀ i ∈ levels, flag u p i = flag u q i) ∧ (Fixed u p 0 ∨ Fixed u q 1)

/-- The two points meet across a sibling boundary. -/
abbrev Adjacent (u : ℤ) (p q : Point) :=
  Fixed u p 1 ∧ Fixed u q 0 ∧ ∃ j ∈ levels, Before u p q j ∧
    ∀ i ∈ levels, j < i → flag u p i = true ∧ flag u q i = false

def Test (u x k : ℤ) :=
  Wins u (B x) (A x k) ∨ Wins u (D x k) (C k) ∨
    Adjacent u (A x k) (B x) ∨ Adjacent u (C k) (D x k)

instance (u x k : ℤ) : Decidable (Test u x k) := by unfold Test; infer_instance

abbrev Panel (u : ℤ) := ∀ x ∈ ([1,2,3,4] : List ℤ), ∀ k ∈ ([0,1,2,3] : List ℤ),
  2*x+k ≤ 8-2*(u%2) → x+2*k < 8-2*(u%2) → Test u x k

theorem digits : ∀ u ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List ℤ),
    Panel u := by decide +kernel

theorem panel (u x k : ℤ) (hl : 0 ≤ u) (hu : u < 16) (hx : 0 < x) (hk : 0 ≤ k)
    (ha : 2*x+k ≤ 8-2*(u%2)) (hb : x+2*k < 8-2*(u%2)) : Test u x k := by
  apply digits u _ x _ k _ ha hb <;> simp only [List.mem_cons,List.not_mem_nil] <;> omega

end Erdos195.Corner.Build
