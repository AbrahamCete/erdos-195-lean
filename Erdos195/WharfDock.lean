import Erdos195.WharfMedian

/-! # A board at every finite initial segment of the signed order -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {p : Ranking} {D : Finset ℤ} {s t : Finset ℕ} {k n r m : ℕ}

def shift (p : Ranking) (z : ℤ) : Ranking := fun q => p (z+q)

def Prefix (p : Ranking) (D : Finset ℤ) :=
  ∀ x ∈ D, ∀ y ∉ D, p x < p y

theorem Prefix.rays (h : Prefix p D) (z : ℤ) :
    Early (right (shift p z)) (above D z) ∧ Early (left (shift p z)) (below D z) :=
  ⟨fun _ a _ c => h _ (above_mem.mp a) _ (mt above_mem.mpr c),
   fun _ a _ c => h _ (below_mem.mp a) _ (mt below_mem.mpr c)⟩

def Actual (A B : Ray) (s t U V H : Finset ℕ) (r k n : ℕ) :=
  Deck A B (fun x y => A x < B y) s t U V H r k n

theorem actual (a : Function.Injective p) (e : FourFree p)
    (u : Early (right p) s) (v : Early (left p) t)
    (i : 2*k ≤ #s) (j : 2*k ≤ #t) (l : 2*n ≤ #s) (m : 2*n ≤ #t)
    (d : 0 < k) (w : 2 ≤ r) (U V H : Finset ℕ) :
    Actual (right p) (left p) s t U V H r k n ∨
    Actual (left p) (right p) t s V U H r k n := by
  have g : Tracks (right p) (left p) p := ⟨Same.refl _,Same.refl _⟩
  have f : dual (cross p) = (fun x y => left p x < right p y) := by
    funext x y
    apply propext
    have q : left p x ≠ right p y := a.ne (by omega)
    exact ⟨fun z => lt_of_le_of_ne (le_of_not_gt z) q, fun z => not_lt_of_ge z.le⟩
  have c := board (right_inj a) (left_inj a) (g.path a e) u v i j l m d w U V H
  rwa [f] at c

def Dock (p : Ranking) (D : Finset ℤ) (U V H : Finset ℕ) (r k n m : ℕ) :=
  ∃ z ∈ D, #(below D z) = m ∧ #(above D z)+m = #D ∧
  (Actual (right (shift p z)) (left (shift p z)) (above D z) (below D z) U V H r k n ∨
   Actual (left (shift p z)) (right (shift p z)) (below D z) (above D z) V U H r k n)

/-- Any admissible spatial cut index m can be used, with fresh-site
masks read relative to that cut. The ranks themselves may have gaps. -/
theorem dock (a : Function.Injective p) (e : FourFree p) (h : Prefix p D)
    (i : 2*k ≤ m) (j : m+2*k ≤ #D) (l : 2*n ≤ m) (v : m+2*n ≤ #D)
    (d : 0 < k) (w : 2 ≤ r) (U V H : Finset ℕ) :
    Dock p D U V H r k n m := by
  obtain ⟨z,t,g,b⟩ := median (show m < #D by omega)
  obtain ⟨b₁,b₂⟩ := h.rays z
  have c : Function.Injective (shift p z) := fun _ _ h => add_left_cancel (a h)
  have f : FourFree (shift p z) := by
    unfold shift
    simpa using affine_fourFree e z 1
  exact ⟨z,t,g,b,actual c f b₁ b₂ (by omega) (by omega) (by omega) (by omega) d w U V H⟩

end Erdos195.Wharf
