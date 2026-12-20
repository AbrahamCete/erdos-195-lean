import Erdos195.Cascade

/-!
# Rigidity of an order without monotone triples on a ray

We only assume a strict total order, not well-foundedness. The order
on an unbroken ray must separate the two parities. The same argument
can then be repeated on any affine copy of the ray.
-/

namespace Erdos195

abbrev RelationZ := ℤ → ℤ → Prop

structure Line (R : RelationZ) : Prop where
  asymm : ∀ {x y}, R x y → ¬ R y x
  trans : ∀ {x y z}, R x y → R y z → R x z
  total : ∀ {x y}, x ≠ y → R x y ∨ R y x

namespace Line

variable {R : RelationZ} {x y z : ℤ}

theorem flip (h : Line R) (hne : x ≠ y) : R y x ↔ ¬ R x y :=
  ⟨fun h₁ => h.asymm h₁, fun hn => (h.total hne).resolve_left hn⟩

theorem rev (h : Line R) : Line (fun x y => R y x) :=
  ⟨fun h₁ => h.asymm h₁, fun h₁ h₂ => h.trans h₂ h₁,
    fun hn => (h.total hn).symm⟩

theorem pull (h : Line R) {s : ℤ → ℤ} (hs : Function.Injective s) :
    Line (fun a b => R (s a) (s b)) :=
  ⟨fun h₁ => h.asymm h₁,fun h₁ h₂ => h.trans h₁ h₂,fun h₁ => h.total (hs.ne h₁)⟩

end Line

/-- On a ray in the ordinary integer order, adjacent comparisons on each
arithmetic progression oscillate. -/
structure Turns (R : RelationZ) (M : ℤ) : Prop extends Line R where
  turn : ∀ x d : ℤ, M ≤ x → 0 < d → (R x (x+d) ↔ ¬ R (x+d) (x+2*d))

namespace Turns

variable {R : RelationZ} {M x d : ℤ}

theorem shift (h : Turns R M) (hx : M ≤ x) (hd : 0 < d) :
    R x (x+d) ↔ R (x+2*d) (x+2*d+d) := by
  have ht := h.turn (x+d) d (by omega) hd
  rw [show x+d+d = x+2*d by ring, show x+d+2*d = x+2*d+d by ring] at ht
  rw [h.turn x d hx hd,ht,not_not]

theorem even_shift (h : Turns R M) (hx : M ≤ x) (hd : 0 < d) (k : ℕ) :
    R x (x+d) ↔ R (x+2*(k:ℤ)*d) (x+2*(k:ℤ)*d+d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, h.shift (x := x+2*(k:ℤ)*d) (d := d) (hx.trans (le_add_of_nonneg_right (by positivity))) hd,
      show x+2*(k:ℤ)*d+2*d = x+2*((k+1:ℕ):ℤ)*d by push_cast; ring]

/-- Comparison along a chord of odd length equals the comparison on the
first edge. A contrary chord forces the same orientation along two edges
of length two an odd number of steps apart. -/
theorem odd_chord (h : Turns R M) (hx : M ≤ x) (k : ℕ) :
    R x (x+(2*(k:ℤ)+1)) ↔ R x (x+1) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    let d : ℤ := 2*(k:ℤ)+3
    have hd : 0 < d := by unfold d; omega
    have inside (u : ℤ) (hu : M ≤ u) : R (u+2) (u+d) ↔ R u (u+1) := by
      have hi := ih (x := u+2) (by omega)
      have hs := h.shift hu (d := 1) (by decide)
      rw [show u+d = u+2+(2*(k:ℤ)+1) by unfold d; ring,hi]
      simpa using hs.symm
    have h₁ := inside x hx
    have h₂ := inside (x+2*d) (by omega)
    have h₃ := h.shift hx hd
    have h₄ := h.even_shift hx (d := 1) (by decide) (k+1+1+1+k)
    rw [show 2*((k+1+1+1+k:ℕ):ℤ)*1 = 2*d by unfold d; omega] at h₄
    have h₅ := h.even_shift (x := x+2) (d := 2) (by omega) (by decide) (k+1)
    rw [show x+2+2*((k+1:ℕ):ℤ)*2 = x+2*d by unfold d; omega] at h₅
    have h₆ := h.turn x 2 hx (by decide)
    rw [show x+2*2 = x+2+2 by ring,h₅] at h₆
    rw [show 2*((k+1:ℕ):ℤ)+1 = d by unfold d; omega]
    constructor
    · intro hx₁
      by_contra hn
      have ha := h.trans hx₁ ((h.flip (by unfold d; omega : x+2 ≠ x+d)).mpr
        (mt h₁.mp hn))
      have hb := h.trans (h₃.mp hx₁)
        ((h.flip (by unfold d; omega : x+2*d+2 ≠ x+2*d+d)).mpr
          (mt h₂.mp (mt h₄.mpr hn)))
      exact h₆.mp ha hb
    · intro hx₁
      by_contra hn
      have ha : ¬ R x (x+2) := fun hc => hn (h.trans hc (h₁.mpr hx₁))
      have hb := not_not.mp (mt h₆.mpr ha)
      exact hn (h₃.mpr (h.trans hb (h₂.mpr (h₄.mp hx₁))))

theorem odd (h : Turns R M) {y : ℤ} (hx : M ≤ x) (hxy : x < y)
    (hp : x%2 ≠ y%2) : R x y ↔ R x (x+1) := by
  let k := ((y-x)/2).toNat
  have he : x+(2*(k:ℤ)+1) = y := by unfold k; omega
  simpa only [he] using h.odd_chord hx k

theorem parity (h : Turns R M) :
    ∃ f : ℤ, 0 ≤ f ∧ f < 2 ∧ ∀ x : ℤ, M ≤ x → (R x (x+1) ↔ x%2 = f) := by
  have class₀ (x : ℤ) (hx : M ≤ x) (hp : x%2 = M%2) :
      R x (x+1) ↔ R M (M+1) := by
    have hs := h.even_shift (x := M) le_rfl (d := 1) (by decide) ((x-M)/2).toNat
    rw [show M+2*(((x-M)/2).toNat:ℤ)*1 = x by omega] at hs
    exact hs.symm
  have class₁ (x : ℤ) (hx : M ≤ x) (hp : x%2 ≠ M%2) :
      R x (x+1) ↔ ¬ R M (M+1) := by
    have hs := h.even_shift (x := M+1) (by omega) (d := 1) (by decide) ((x-M-1)/2).toNat
    rw [show M+1+2*(((x-M-1)/2).toNat:ℤ)*1 = x by omega] at hs
    have ht := h.turn M 1 le_rfl (by decide)
    rw [show M+2*1 = M+1+1 by omega,hs] at ht
    rw [ht,not_not]
  by_cases hm : R M (M+1)
  · refine ⟨M%2,by omega,by omega,?_⟩
    intro x hx
    by_cases hp : x%2 = M%2
    · exact iff_of_true ((class₀ x hx hp).mpr hm) hp
    · exact iff_of_false (fun h => (class₁ x hx hp).mp h hm) hp
  · refine ⟨1-M%2,by omega,by omega,?_⟩
    intro x hx
    by_cases hp : x%2 = M%2
    · exact iff_of_false (mt (class₀ x hx hp).mp hm) (by omega)
    · exact iff_of_true ((class₁ x hx hp).mpr hm) (by omega)

end Turns
end Erdos195
