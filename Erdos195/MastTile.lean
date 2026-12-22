import Erdos195.MastAim
import Erdos195.MastPaint

/-! # A complete word on each Cartesian product -/

namespace Erdos195.Mast
open Erdos195.Keel

open Erdos195.RayMerge

variable {κ : Type} {K N k d z δ a h i j : ℕ} {s : Bool}
    {A B : Ray} {C : ℕ → ℕ → κ} {c : κ} {w : Stamp}

/-- Both endpoints move independently; the common step of the original
four is their sum plus one, and varies with both indices. -/
structure Tile (K N k d z δ : ℕ) (A B : Ray) (C : ℕ → ℕ → κ)
    (a h : ℕ) (w : Stamp) (c : κ) : Prop where
  frame : Frame K N a h
  base : Read A B (first a d z) (other a h d z) w
  cells : ∀ i j : ℕ, i < k → j < k →
    let x := first a d z+δ*i
    let y := other a h d z+δ*j
    d ≤ x ∧ K*(x+1) ≤ y ∧ C x y = c ∧ Read A B x y w

/-- A witness for each of the eight independent one-sign requests. -/
def Bank (K N k d z δ : ℕ) (A B : Ray) (C : ℕ → ℕ → κ) :=
  ∀ q : ℕ, 0 < q → q ≤ 2 → ∀ u s : Bool, ∃ a h : ℕ, ∃ w : Stamp, ∃ c : κ,
    outer q u w = s ∧ Tile K N k d z δ A B C a h w c

theorem bank (f : Rich K N) (ha : Function.Injective A) (ca : RayMerge.Clean A)
    (hb : Function.Injective B) (cb : RayMerge.Clean B) (hz : z < d)
    (p : Stencil K N k d z δ (fun x y => (word A B x y,C x y))) :
    Bank K N k d z δ A B C := by
  intro q hq hq' u s
  obtain ⟨a,h,g,e⟩ := Sights.aim (f q hq hq' u) hq hq' ha ca hb cb s hz
  refine ⟨a,h,_,C (first a d z) (other a h d z),e,g,read ha hb _ _,?_⟩
  intro i j hi hj
  obtain ⟨l,b,m⟩ := p g i j hi hj
  refine ⟨l,b,congrArg Prod.snd m,?_⟩
  have v := congrArg Prod.fst m
  dsimp only at v ⊢
  rw [←v]
  exact read ha hb _ _

theorem Tile.arrow (v : Tile K N k d z δ A B C a h w c) (e : Match s w)
    (hi : i < k) (hj : j < k) :
    Arrow A B s (first a d z+δ*i) (other a h d z+δ*j) :=
  (v.cells i j hi hj).2.2.2.arrow.mp e

theorem Tile.lock (v : Tile K N k d z δ A B C a h w c) (g : NoCross A B)
    (hi : i < k) (hj : j < k)
    (e : Across A B (!s) (first a d z+δ*i) (other a h d z+δ*j)) :
    ¬ Match s w := (v.cells i j hi hj).2.2.2.lock g e

/-- Failure to buy the outgoing arrow at *either* near-double gate
costs a whole product of long inversions, not just one exception. -/
theorem Tile.invert (v : Tile K N k d z δ A B C a h w c) {u : Bool}
    (p : outer 1 u w = true) (b : ¬ Match true w)
    (hi : i < k) (hj : j < k) :
    let x := first a d z+δ*i
    let y := other a h d z+δ*j
    A (x+(x+y+1)) < A x := by
  have f : radial w = false := by
    by_contra! h
    have := Bool.eq_true_of_not_eq_false h
    cases u
    · exact b (Or.inl ⟨this,p⟩)
    exact b (Or.inr (Or.inl ⟨this,p⟩))
  exact (sign_cut (v.cells i j hi hj).2.2.2.2.2.1).2.mp f

end Erdos195.Mast
