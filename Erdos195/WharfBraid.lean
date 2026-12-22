import Erdos195.WharfRails

/-! # A common sign, distinct gaps and pairwise disjoint six-site witnesses -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {p : Ranking} {D : Finset ℤ} {s t X Y : Finset ℕ}
    {z e : ℤ} {x y k n l m : ℕ} {b : Bool}

variable {f : ℕ → ℕ} {i j : ℕ}

structure Braid (p : Ranking) (D : Finset ℤ) (z e : ℤ)
    (s t : Finset ℕ) (b : Bool) (X : Finset ℕ) (f : ℕ → ℕ) : Prop where
  frame : Frame p D z e s t
  inj : Set.InjOn f (X : Set ℕ)
  noMeet : Private (fun x => {x}) 2 X f
  occ : ∀ x ∈ X, Occurs p z e s t b x (f x)

variable (d : Braid p D z e s t b X f)

include d in
theorem Braid.outer (u : x ∈ X) (v : y ∈ X) (l : i ≤ 2) (m : j ≤ 2)
    (g : rad x (f x) i = rad y (f y) j) : x = y := by
  cases i <;> cases j
  · simpa [rad] using g
  · rename_i j
    have q := ((d.occ y v).2.2.2.1.2.2 j (by omega)).1
    rw [union_empty] at q
    exact (q ((show x = site y (f y) j by simpa [rad,site] using g) ▸ (d.occ x u).1)).elim
  · rename_i i
    have q := ((d.occ x u).2.2.2.1.2.2 i (by omega)).1
    rw [union_empty] at q
    exact (q ((show site x (f x) i = y by simpa [rad,site] using g).symm ▸ (d.occ y v).1)).elim
  exact (d.noMeet.outer u v (mem_singleton_self _) (mem_singleton_self _)
    (by omega) (by omega) g).1

include d in
theorem Braid.inner (u : x ∈ X) (v : y ∈ X) (l : i ≤ 2) (m : j ≤ 2)
    (g : rad (f x) x i = rad (f y) y j) : x = y := by
  cases i <;> cases j
  · exact d.inj u v (by simpa [rad] using g)
  · rename_i j
    have q := ((d.occ y v).2.2.2.1.2.2 j (by omega)).2
    rw [union_empty] at q
    exact (q ((show f x = site (f y) y j by simpa [rad,site] using g) ▸ (d.occ x u).2.1)).elim
  · rename_i i
    have q := ((d.occ x u).2.2.2.1.2.2 i (by omega)).2
    rw [union_empty] at q
    exact (q ((show site (f x) x i = f y by simpa [rad,site] using g).symm ▸ (d.occ y v).2.1)).elim
  exact (d.noMeet.inner u v (mem_singleton_self _) (mem_singleton_self _)
    (by omega) (by omega) g).1

include d in
theorem Braid.unique {w : ℤ} (u : x ∈ X) (v : y ∈ X)
    (a : Six (lift z e b (x,f x)) w) (c : Six (lift z e b (y,f y)) w) : x = y := by
  obtain ⟨i,l,g⟩ := cover_lift a
  obtain ⟨j,m,h⟩ := cover_lift c
  have E : e ≠ 0 := by have := d.frame.sign;omega
  rcases g with rfl|rfl <;> rcases h with p|p
  · exact d.outer u v l m (Int.ofNat_inj.mp (mul_left_cancel₀ E (add_left_cancel p)))
  · exact (directions d.frame.sign p).elim
  · exact (directions d.frame.sign p.symm).elim
  exact d.inner u v l m (Int.ofNat_inj.mp (mul_left_cancel₀ (neg_ne_zero.mpr E) (add_left_cancel p)))

end Erdos195.Wharf
