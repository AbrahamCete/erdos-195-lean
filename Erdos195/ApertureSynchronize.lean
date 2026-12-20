import Erdos195.ApertureRange

/-!
# An external point synchronizes two distant windows

Use three centres b, b+2, b+4. At least one centre has both its
third and fourth points non-minimal in the corresponding three lists.
This gives the two incoming edges needed by the bridge lemma; crucially
one needs neither a child sign nor any regularity at the fourth point.
-/

namespace Erdos195.Inward.View

variable {K : ℕ} {v : View K} {a b x y z : ℤ}

private theorem choose_three (f g : ℤ → ℕ) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    ∃ i j k : ℤ, 0 ≤ i ∧ i ≤ 2 ∧ 0 ≤ j ∧ j ≤ 2 ∧ 0 ≤ k ∧ k ≤ 2 ∧
      f j < f i ∧ g k < g i := by
  have cmp (p : ℤ → ℕ) (h : Function.Injective p) :
      p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2 :=
    ⟨h.ne (by decide),h.ne (by decide),h.ne (by decide)⟩
  have hh (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 2)
      (hu : f 0 < f i ∨ f 1 < f i ∨ f 2 < f i)
      (hv : g 0 < g i ∨ g 1 < g i ∨ g 2 < g i) :
      ∃ j k : ℤ, 0 ≤ i ∧ i ≤ 2 ∧ 0 ≤ j ∧ j ≤ 2 ∧ 0 ≤ k ∧ k ≤ 2 ∧
        f j < f i ∧ g k < g i := by
    rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv <;>
      exact ⟨_,_,hi,hi',by first | exact le_rfl | decide,by decide,by decide,by decide,hu,hv⟩
  have := cmp f hf
  have := cmp g hg
  by_cases h : (f 1 < f 0 ∨ f 2 < f 0) ∧ (g 1 < g 0 ∨ g 2 < g 0)
  · exact ⟨0,hh 0 (by decide) (by decide) (by omega) (by omega)⟩
  by_cases h' : (f 0 < f 1 ∨ f 2 < f 1) ∧ (g 0 < g 1 ∨ g 2 < g 1)
  · exact ⟨1,hh 1 (by decide) (by decide) (by omega) (by omega)⟩
  exact ⟨2,hh 2 (by decide) (by decide) (by omega) (by omega)⟩

/-- An incoming edge may be on either side of the endpoint. -/
theorem Room.nonminimal {J : ℤ} (h : v.Room x J) (hxy : x < y)
    (hu : v.u y ≤ 3*v.u x) (hp : x%2 ≠ y%2) (hi : v.p x < v.p (x+1))
    (hj : v.p z < v.p y) (he : z%2 = y%2)
    (hl : y-z ≤ J) (hr : z-y ≤ J) : v.p x < v.p y := by
  have hn : y ≠ z := by rintro rfl; omega
  by_cases hz : z < y
  · exact h.arriving hxy hu hp (by omega) (by omega) hl hi
      (by rwa [show y-(y-z) = z by omega])
  obtain ⟨H,hh,ht,w⟩ := h.local_grid
  have ha := (w.patch y hxy.le).either (a := y-(z-y)) (by omega) (by omega : 0 < z-y)
    (by omega)
  rw [show y-(z-y)+(z-y) = y by omega,show y-(z-y)+2*(z-y) = z by omega] at ha
  exact h.arriving hxy hu hp (by omega) (by omega) hr hi (ha.resolve_right (v.line.asymm hj))

theorem synchronize (v : View K) (a b : ℤ) (hab : a%2 ≠ b%2)
    (hb : ∀ i : ℤ, 0 ≤ i → i ≤ 2 →
      v.Room (b+2*i) 12 ∧ v.Room (2*(b+2*i)-a) 12 ∧
      v.u a < v.u (b+2*i) ∧ -v.u (b+2*i) ≤ v.u a ∧ v.p a < v.p (b+2*i) ∧
      v.p (b+2*i) < v.p (b+2*i+1)) :
    ∃ z, 2*b-a+1 ≤ z ∧ z ≤ 2*b-a+9 ∧ z%2 = b%2 ∧ v.p z < v.p (z+1) := by
  let c (i : ℤ) := 2*(b+2*i)-a
  let d (i : ℤ) := 3*(b+2*i)-2*a
  obtain ⟨i,j,k,hi,hi',hj,hj',hk,hk',hp,hq⟩ :=
    choose_three (fun i => v.p (c i)) (fun i => v.p (d i))
      (fun _ _ he => by have := v.inj he; unfold c at this; omega)
      (fun _ _ he => by have := v.inj he; unfold d at this; omega)
  obtain ⟨h₁,h₂,hu,hl,hr,hs⟩ := hb i hi hi'
  change v.Room (c i) 12 at h₂
  have hc : v.u (c i) = 2*v.u (b+2*i)-v.u a := v.third _ _
  have hd : v.u (d i) = 3*v.u (b+2*i)-2*v.u a := v.fourth _ _
  have ht := v.mono.lt_iff_lt.mp hu
  have he := h₁.nonminimal (y := c i) (by unfold c; omega) (by omega)
    (by unfold c; omega) hs hp (by unfold c; omega) (by unfold c; omega) (by unfold c; omega)
  have hn : ¬ v.p (c i) < v.p (c i+1) := by
    intro hy
    exact v.free _ _ hr he (h₂.nonminimal (y := d i) (by unfold c d; omega)
      (by omega) (by unfold c d; omega) hy hq (by unfold d; omega)
      (by unfold d; omega) (by unfold d; omega))
  obtain ⟨H,hh,w⟩ := h₂.unit
  have hy := (w.patch (c i) le_rfl).either (a := c i) (by omega)
    (by decide : (0:ℤ) < 1) (by omega)
  refine ⟨c i+1,by unfold c; omega,by unfold c; omega,by unfold c; omega,?_⟩
  rw [show c i+1+1 = c i+2*1 by omega]
  exact hy.resolve_left hn

end Erdos195.Inward.View
