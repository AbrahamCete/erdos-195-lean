import Erdos195.RotorSpray
import Erdos195.PaletteShape

/-!
# Wider priority comparisons remove the exceptional terminal class

The weaker two-thirds cone permits a terminal priority concentrated
in a single residue of arbitrarily high dyadic depth in the finite
tests.  The rotor theorem excludes it when same-sign comparisons up to
factor two (less a fixed additive margin) are imposed.
-/

namespace Erdos195.Palette

def Wide (f : ℤ → ℕ) (p : Ranking) : Prop :=
  ∃ N : ℤ, 0 < N ∧ ∀ x y : ℤ,
    ((N ≤ x ∧ N ≤ y ∧ x+N ≤ 2*y) ∨ (x ≤ -N ∧ y ≤ -N ∧ -x+N ≤ -2*y)) →
    f x < f y → p x < p y

/-- At each step remove a uniform faster child. Ties are allowed. -/
inductive Ramp : ℕ → (ℤ → ℕ) → Prop
  | flat {k f} (same : Flat f) : Ramp k f
  | step {k f j i} (bits : j+i = 1) (order : Before (part j f) (part i f))
      (same : Flat (part j f)) (rest : Ramp k (part i f)) : Ramp (k+1) f

def Escape4 (f : ℤ → ℕ) : Prop :=
  ∀ a d : ℤ, 0 < d → ∃ x y : ℤ, x%4 = 0 ∧ y%4 ≠ 0 ∧ f (a+d*y) ≤ f (a+d*x)

variable {p : Ranking} {f : ℤ → ℕ} {k n M : ℕ}

theorem Wide.cone (g : Wide f p) (m : ℤ) : Cone f p m := by
  obtain ⟨N,hN,he⟩ := g
  exact ⟨10*(N.natAbs+m.natAbs+1),fun x y hx hs hw => he x y (by omega)⟩

theorem Wide.affine (g : Wide f p) (a d : ℤ) (hd : 0 < d) :
    Wide (fun x => f (a+d*x)) (fun x => p (a+d*x)) := by
  obtain ⟨N,hN,he⟩ := g
  let L := N+3*(a.natAbs:ℤ)+1
  have hp : 0 < L := by unfold L; omega
  have hl : L ≤ d*L := by nlinarith
  refine ⟨L,hp,fun x y hs hxy => he _ _ ?_ hxy⟩
  rcases hs with ⟨hx,hy,h⟩ | ⟨hx,hy,h⟩
  · have x' := mul_le_mul_of_nonneg_left hx hd.le
    have y' := mul_le_mul_of_nonneg_left hy hd.le
    have h' := mul_le_mul_of_nonneg_left h hd.le
    rw [mul_add,mul_left_comm d 2] at h'
    have hm : N+3*(a.natAbs:ℤ) < L := by unfold L; omega
    exact Or.inl (by omega)
  have x' := mul_le_mul_of_nonneg_left hx hd.le
  have y' := mul_le_mul_of_nonneg_left hy hd.le
  have h' := mul_le_mul_of_nonneg_left h hd.le
  rw [mul_add,mul_neg,mul_left_comm d (-2)] at h'
  rw [mul_neg] at x' y'
  have hm : N+3*(a.natAbs:ℤ) < L := by unfold L; omega
  exact Or.inr (by omega)

theorem Wide.escape (g : Wide f p) (hi : Function.Injective p) (h4 : FourFree p) :
    Escape4 f := by
  intro a d hd
  obtain ⟨N,hN,he⟩ := g.affine a d hd
  obtain ⟨x,y,hx,hy,hs,hh,hj,hl,_,hw⟩ :=
    Rotor.one (affine_inj hi a hd.ne') (affine_fourFree h4 a d) N N
  exact ⟨x,y,hh,hj,le_of_not_gt fun h => hw.not_ge (he x y (by omega) h).le⟩

theorem Escape4.child (g : Escape4 f) (j : ℕ) : Escape4 (part j f) := by
  intro a d hd
  obtain ⟨x,y,hx,hy,h⟩ := g (2*a+j) (2*d) (by omega)
  refine ⟨x,y,hx,hy,?_⟩
  unfold part
  rw [show 2*(a+d*y)+j = 2*a+j+2*d*y by ring,
      show 2*(a+d*x)+j = 2*a+j+2*d*x by ring]
  exact h

theorem Tip.ramp (g : Tip M k f) (he : Escape4 f) : Ramp k f := by
  obtain ⟨t,a,b,ht,hb,h⟩ := g.form
  by_cases eq : b = M
  · subst b
    exact .flat fun x y => by simp [h]
  match t with
  | 0 =>
    exact .flat fun x y => by simp [h]
  | 1 =>
    have flat (j : ℕ) : Flat (part j f) := by
      intro x y
      unfold part
      rw [h,h]
      simp only [pow_one]
      have v : (2:ℤ) ∣ 2*x+j-a ↔ (2:ℤ) ∣ 2*y+j-a := by omega
      simp only [v]
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨j,i,bits,order,_⟩ := g.laws.1.sides
      exact .step bits order (flat j) (.flat (flat i))
  | t+2 =>
    let d := (2:ℤ)^t
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨x,y,hx,hy,hv⟩ := he a d hd
    have dv (w : ℤ) : (2:ℤ)^(t+2) ∣ a+d*w-a ↔ w%4 = 0 := by
      rw [add_sub_cancel_left,pow_add,show (2:ℤ)^2 = 4 by decide]
      change d*4 ∣ d*w ↔ _
      rw [mul_dvd_mul_iff_left hd.ne',Int.dvd_iff_emod_eq_zero]
    rw [h,h,ite_eq_left ((dv x).mpr hx),ite_eq_right (mt (dv y).mp hy)] at hv
    omega

theorem Stair.ramp (h : Stair k f) (he : Escape4 f) : Ramp k f := by
  induction h with
  | tip h => exact h.ramp he
  | step bits order same _ ih => exact .step bits order same (ih (he.child _))

theorem Wide.ramp (g : Wide f p) (hi : Function.Injective p) (h4 : FourFree p)
    (hp : Period (modulus k n) f) : Ramp k f :=
  ((g.cone _).stair hi h4 hp).ramp (g.escape hi h4)

end Erdos195.Palette
