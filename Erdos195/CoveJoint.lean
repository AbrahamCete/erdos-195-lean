import Erdos195.CoveLock

/-! # One common parity even when the thresholds differ -/

namespace Erdos195.Cove
open Erdos195.Gale Finset

variable {p : Ranking} {T U : ℕ} {l r a b x y u v : ℤ}

structure Core (l r a b : ℤ) : Prop where
  range : a ≤ b
  left : l+320*(b-a) ≤ a
  right : b+320*(b-a) ≤ r

theorem Core.contains (c : Core l r a b) (h : Inside a b x) : Inside l r x := by
  obtain ⟨_,_,_⟩ := c
  unfold Inside at h ⊢
  omega

theorem Core.padded (c : Core l r a b) (hx : Inside a b x) (hy : Inside a b y) :
    Padded l r x y := by
  have hh : |y-x| ≤ b-a := abs_le.mpr (by unfold Inside at *;omega)
  obtain ⟨_,_,_⟩ := c
  unfold Inside at hx hy
  unfold Padded
  omega

/-- A point strictly between the two times is impossible at a
midpoint of earlier and later sites. Halve until parity splits. -/
private theorem divide (w : Field p T l r) (c : Core l r a b)
    (ht : T ≤ U) {x y : ℤ} (hx : Inside a b x) (hy : Inside a b y)
    (ex : p x < T) (ey : U ≤ p y) :
    ∃ i j : ℤ, Inside a b i ∧ Inside a b j ∧ i%2 ≠ j%2 ∧ p i < T ∧ U ≤ p j := by
  by_cases e : x%2 ≠ y%2
  · exact ⟨x,y,hx,hy,e,ex,ey⟩
  let m := (x+y)/2
  have hm : x+y=2*m := by unfold m;omega
  have hm' : Inside a b m := by unfold Inside at hx hy ⊢;omega
  have ne : x ≠ y := by rintro rfl;omega
  by_cases q : p m < T
  · exact divide w c ht hm' hy q ey
  have h : U ≤ p m := by
    by_contra! hbad
    have := w.same x m y (c.contains hx) (c.contains hm') (c.contains hy) hm (by omega) (by omega)
    simp [paint,ex,show ¬p y < T by omega] at this
  exact divide w c ht hx hm' ex h
termination_by (x-y).natAbs
decreasing_by all_goals omega

theorem joint (w : Field p T l r) (g : Field p U l r)
    (c : Core l r a b) (ht : T ≤ U)
    (hx : Inside a b x) (hy : Inside a b y) (hu : Inside a b u) (hv : Inside a b v)
    (ox : x%2 ≠ y%2) (ou : u%2 ≠ v%2)
    (ex : p x < T) (ey : T ≤ p y) (eu : p u < U) (ev : U ≤ p v) :
    x%2=u%2 := by
  obtain ⟨i,j,hi,hj,ho,ei,ej⟩ := divide w c ht hx hv ex ev
  have p₀ := lock w (c.padded hx hy) (c.padded hi hj) ox ho ex ey ei (ht.trans ej)
  have p₁ := lock g (c.padded hu hv) (c.padded hi hj) ou ho eu ev (lt_of_lt_of_le ei ht) ej
  exact p₀.trans p₁.symm

end Erdos195.Cove
