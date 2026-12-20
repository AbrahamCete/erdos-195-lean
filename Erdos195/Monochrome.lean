import Erdos195.Barrage
import Erdos195.FiniteColours

/-! # Monochromatic fans for both endpoint parities -/

namespace Erdos195.Barrage

/-- The gap bound is uniform in the rank cutoff and the colouring.
The centre is selected before the colouring: the colour of the start
may encode colours or order types of the entire five-point pattern. -/
def Both (P : Ranking → ℕ → ℤ → ℤ → ℤ → Prop) (p : Ranking) : Prop :=
  ∀ k c : ℕ, ∃ D : ℕ, ∀ (n : ℕ) (f : ℤ), 0 ≤ f → f < 2 →
    ∃ y : ℤ, ∀ C : ℤ → Fin (c+1), ∃ a d : ℤ, ∃ u : Fin (c+1),
      0 < d.natAbs ∧ d.natAbs ≤ D ∧
        ∀ i : ℕ, i < k → P p n f y (a + d*i) ∧ C (a + d*i) = u

variable {p : Ranking}

theorem Outward.both (h : Outward p) : Both Outer p := by
  intro k c
  obtain ⟨W,hW⟩ := colour_interval k (Fin (c+1))
  refine ⟨2*W,?_⟩
  intro n f hf hf'
  obtain ⟨y,a,ha⟩ := h n W f hf hf'
  refine ⟨y,?_⟩
  intro C
  obtain ⟨b,d,u,hd,hD,h⟩ := hW (fun i => C (a-2*i))
  refine ⟨a-2*b,-2*(d:ℤ),u,by omega,by omega,?_⟩
  intro i hi
  rw [show a-2*(b:ℤ)+ -2*(d:ℤ)*i = a-2*((b+d*i:ℕ):ℤ) by push_cast; ring]
  exact ⟨ha _ (h i hi).1,(h i hi).2⟩

theorem Everywhere.both (hp : Function.Injective p) (h : Everywhere p) :
    Both Crossing p := by
  classical
  obtain ⟨r,hr,h⟩ := h
  intro k c
  obtain ⟨W,hW⟩ := colour_interval k (Fin r × Fin (c+1))
  refine ⟨4*W,?_⟩
  intro n f hf hf'
  obtain ⟨t,ht⟩ := h n W
  obtain ⟨B,hB⟩ := radius hp t
  let y := 2*(B:ℤ)+1-f
  have he : 1-y%2 = f := by unfold y; omega
  obtain ⟨a,_,ha⟩ := ht y (hB y (by unfold y; omega))
  rw [he] at ha
  have hall (i : ℕ) : ∃ j : Fin r, i < W → Crossing p n f y (a+4*((i:ℤ)+j.val)) := by
    by_cases hi : i < W
    · obtain ⟨j,hj,h⟩ := ha i hi
      exact ⟨⟨j,hj⟩,fun _ => h⟩
    · exact ⟨⟨0,hr⟩,fun h => (hi h).elim⟩
  choose offset ho using hall
  refine ⟨y,?_⟩
  intro C
  obtain ⟨b,d,⟨j,u⟩,hd,hD,hc⟩ :=
    hW (fun i => (offset i,C (a+4*((i:ℤ)+(offset i).val))))
  refine ⟨a+4*((b:ℤ)+j.val),4*(d:ℤ),u,by omega,by omega,?_⟩
  intro i hi
  obtain ⟨hw,hh⟩ := hc i hi
  obtain ⟨he',hc'⟩ := Prod.mk.inj hh
  rw [show a+4*((b:ℤ)+j.val)+4*(d:ℤ)*i = a+4*(((b+d*i:ℕ):ℤ)+j.val) by push_cast; ring,
    ← he']
  exact ⟨ho _ hw,hc'⟩

/-- One of the three fixed lattices works for *every* length and
every colour count, and it works for both endpoint bits. -/
theorem monochromatic_fans (hp : Function.Injective p) :
    Both Outer (child p 0) ∨ Both Outer (child p 1) ∨ Both Crossing p := by
  rcases dichotomy hp with h | h | h
  · exact Or.inl h.both
  · exact Or.inr (Or.inl h.both)
  · exact Or.inr (Or.inr (h.both hp))

/-- The same trichotomy holds inside any nonconstant affine lattice. -/
theorem affine_fans (hp : Function.Injective p) (a b : ℤ) (hb : b ≠ 0) :
    let q : Ranking := fun i => p (a+b*i)
    Both Outer (child q 0) ∨ Both Outer (child q 1) ∨ Both Crossing q := by
  exact monochromatic_fans (p := fun i => p (a+b*i)) (fun _ _ h =>
    mul_left_cancel₀ hb (add_left_cancel (hp h)))

end Erdos195.Barrage
