import Erdos195.SpanBoard

/-! # A two-level forward comparison implies the entire odd chord

In this finite calculation all positions are coefficients of the
possibly very long chord. F q i denotes the sign of a *short* edge at
mesh q in the underlying grid. Only levels 1, 2 and 4 are read.
-/

namespace Erdos195.Swell

abbrev Here (i : ℤ) := -16 ≤ i ∧ i ≤ 17
abbrev Level (i : ℤ) := i=1 ∨ i=2 ∨ i=4

structure Scheme (p : Erdos195.Span.Clock) (F : ℤ → ℤ → Prop) : Prop where
  inj : Function.Injective p
  free : ∀ a b, p a < p b → p b < p (2*b-a) → p (2*b-a) < p (3*b-2*a) → False
  toggle : ∀ {i j q : ℤ}, Here i → Here j → Level q →
    (∃ z, z%2 = 1 ∧ j = i+q*z) → (F q j ↔ ¬F q i)
  send : ∀ {i j q : ℤ}, Here i → Here j → (q=1 ∨ q=2) →
    (∃ z, z%2 = 1 ∧ j = i+q*z) → i < j →
    F q i → (F (2*q) i ∨ ¬F (2*q) j) → p i < p j

namespace Scheme
variable {p : Erdos195.Span.Clock} {F : ℤ → ℤ → Prop} (w : Scheme p F)
include w

private theorem west (h : F 1 0) (e : ¬F 2 0) (f : F 2 1) : p 0 < p (-1) := by
  obtain ⟨a,ha,hc⟩ : ∃ a : ℤ, (a = -3 ∨ a = -7) ∧ F 4 a := by
    have := w.toggle (i := -3) (j := -7) (q := 4) (by decide) (by decide) (by decide)
      ⟨-1,by decide,by decide⟩
    by_cases hc : F 4 (-3)
    · exact ⟨_,.inl rfl,hc⟩
    exact ⟨_,.inr rfl,this.mpr hc⟩
  have h₁ : F 1 (2*a) := by
    have hh := w.toggle (i := 0) (j := 1) (q := 1) (by decide) (by decide)
      (by decide) ⟨1,by decide,by decide⟩
    exact (w.toggle (i := 1) (j := 2*a) (q := 1) (by decide) (by unfold Here;omega)
      (by decide) ⟨2*a-1,by omega,by omega⟩).mpr (fun g => hh.mp g h)
  have h₂ : F 2 (2*a) := (w.toggle (i := 0) (j := 2*a) (q := 2) (by decide)
    (by unfold Here;omega) (by decide) ⟨a,by omega,by omega⟩).mpr e
  have h₃ : ¬F 2 (-a) := fun g => (w.toggle (i := 1) (j := -a) (q := 2)
    (by decide) (by unfold Here;omega) (by decide) ⟨(-a-1)/2,by omega,by omega⟩).mp g f
  have h₄ : F 2 a := by
    have hn := (w.toggle (i := 1) (j := -1) (q := 2) (by decide) (by decide)
      (by decide) ⟨-1,by decide,by decide⟩).not.mpr (not_not.mpr f)
    exact (w.toggle (i := -1) (j := a) (q := 2) (by decide) (by unfold Here;omega)
      (by decide) ⟨(a+1)/2,by omega,by omega⟩).mpr hn
  have p₁ := w.send (i := 2*a) (j := a) (q := 1) (by unfold Here;omega) (by unfold Here;omega)
    (by decide) ⟨-a,by omega,by omega⟩ (by omega) h₁ (.inl h₂)
  have p₂ := w.send (i := 0) (j := -a) (q := 1) (by decide) (by unfold Here;omega)
    (by decide) ⟨-a,by omega,by omega⟩ (by omega) h (.inr h₃)
  have p₃ := w.send (i := a) (j := -1) (q := 2) (by unfold Here;omega) (by decide)
    (by decide) ⟨(-1-a)/2,by omega,by omega⟩ (by omega) h₄ (.inl hc)
  refine lt_trans ((lt_or_gt_of_ne (w.inj.ne (show 0 ≠ a by omega))).resolve_right ?_) p₃
  intro g
  have := w.free (2*a) a p₁
  rw [show 2*a-2*a=0 by omega,show 3*a-2*(2*a) = -a by omega] at this
  exact this g p₂

private theorem flip : Scheme (fun i => -p (1-i)) (fun q i => ¬ F q (1-i)) where
  inj := by
    intro i j h
    have := w.inj (neg_injective h)
    omega
  free a b h k l := by
    have := w.free (1-(3*b-2*a)) (1-(2*b-a)) (neg_lt_neg_iff.mp l)
    rw [show 2*(1-(2*b-a))-(1-(3*b-2*a)) = 1-b by omega,
      show 3*(1-(2*b-a))-2*(1-(3*b-2*a)) = 1-a by omega] at this
    exact this (neg_lt_neg_iff.mp k) (neg_lt_neg_iff.mp h)
  toggle := by
    rintro i j q hi hj hq ⟨z,hz,h⟩
    exact (w.toggle (i := 1-i) (j := 1-j) (by unfold Here at *;omega)
      (by unfold Here at *;omega) hq ⟨-z,by omega,by rw [mul_neg];omega⟩).not
  send := by
    rintro i j q hi hj hq ⟨z,hz,h⟩ hij hf he
    have hi' : Here (1-i) := by unfold Here at *;omega
    have hj' : Here (1-j) := by unfold Here at *;omega
    have he' : ∃ t, t%2=1 ∧ 1-i = 1-j+q*t := ⟨z,hz,by omega⟩
    have hf' := (w.toggle hj' hi' (q := q) (by unfold Level;omega) he').not.mp hf
    apply neg_lt_neg
    apply w.send hj' hi' hq he' (by omega) (not_not.mp hf')
    exact he.elim Or.inr (fun hi => Or.inl (not_not.mp hi))

/-- The difficult configuration has *both* double jumps facing the wrong way. -/
theorem forward (h : F 1 0) : p 0 < p 1 := by
  refine (lt_or_gt_of_ne (w.inj.ne (show (0:ℤ) ≠ 1 by decide))).resolve_right ?_
  intro g
  have hn : ¬(F 2 0 ∨ ¬F 2 1) := fun he => (not_lt.mpr g.le)
    (w.send (i := 0) (j := 1) (q := 1) (by decide) (by decide) (by decide)
      ⟨1,by decide,by decide⟩ (by decide) h he)
  have he := not_or.mp hn
  have p₁ := w.west h he.1 (not_not.mp he.2)
  have hf : ¬F 1 1 := fun k => (w.toggle (i := 0) (j := 1) (q := 1)
    (by decide) (by decide) (by decide) ⟨1,by decide,by decide⟩).mp k h
  have p₂ : p 2 < p 1 := neg_lt_neg_iff.mp (w.flip.west hf he.2 he.1)
  exact w.free 2 1 p₂ g p₁

end Scheme

end Erdos195.Swell
