import Erdos195.ReefLattice

/-! # A single signed odd factor for arbitrarily late guided turns -/

namespace Erdos195.Reef
open Filter

variable {N : ℕ} {a : Guide N} {p : Ranking} {r d y z : ℤ} {T j : ℕ}

theorem Hit.earlier (h : Hit p N r d z T j y) {S : ℕ} (ht : S ≤ T) :
    Hit p N r d z S j y :=
  ⟨h.1,h.2.1,ht.trans h.2.2.1,h.2.2.2⟩

/-- Finite choice of a color before every time and resolution cut. -/
theorem palette {C : ℤ} {P : ℤ → ℕ → Prop}
    (h : ∀ i, ∃ z, |z| ≤ C ∧ z%2 = 1 ∧ P z i) :
    ∃ z, |z| ≤ C ∧ z%2 = 1 ∧ ∃ᶠ i in atTop, P z i := by
  let S := (Finset.Icc (-(C)) (C)).filter (fun z => z%2=1)
  have he : ∃ᶠ i in atTop, ∃ z ∈ S, P z i := by
    refine frequently_atTop.mpr fun i => ⟨i,le_rfl,?_⟩
    obtain ⟨z,hz,ho,hp⟩ := h i
    exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      (by rw [abs_eq_max_neg] at hz;constructor <;> omega),ho⟩,hp⟩
  obtain ⟨z,hz,hp⟩ := (S.frequently_exists).mp he
  obtain ⟨hh,ho⟩ := Finset.mem_filter.mp hz
  have := Finset.mem_Icc.mp hh
  exact ⟨z,by rw [abs_eq_max_neg];omega,ho,hp⟩

theorem color {P : ℤ → ℕ → Prop}
    (h : ∀ i, ∃ z, |z| ≤ alphabet N ∧ z%2 = 1 ∧ P z i) :
    ∃ z, |z| ≤ alphabet N ∧ z%2 = 1 ∧ ∃ᶠ i in atTop, P z i := palette h

def Frequent (p : Ranking) (a : Guide N) (r d z : ℤ) :=
  ∀ J T : ℕ, ∃ j y, J ≤ j ∧ a.cost j y ≤ credit N ∧ Hit p N r d z T j y

theorem fixed (a : Guide N) (hp : Function.Injective p) (h4 : FourFree p)
    (r d : ℤ) (hd : 0 < d) :
    ∃ z, |z| ≤ alphabet N ∧ z%2=1 ∧ Frequent p a r d z := by
  have h (i : ℕ) : ∃ z, |z| ≤ alphabet N ∧ z%2=1 ∧
      ∃ j y, i ≤ j ∧ a.cost j y ≤ credit N ∧ Hit p N r d z i j y := by
    obtain ⟨u,hu⟩ := a.clean i
    obtain ⟨j,y,z,hj,_,hz,ho,hc,hw⟩ := restart a hp h4 r d hd (dvd_mul_right N i) u i
    have := le_mul_of_one_le_left (Nat.zero_le i) (show 1 ≤ N by have := a.size;omega)
    exact ⟨z,hz,ho,j,y,by omega,by omega,hw⟩
  obtain ⟨z,hz,ho,hf⟩ := color h
  refine ⟨z,hz,ho,fun J T => ?_⟩
  obtain ⟨i,hi,j,y,hj,hc,hw⟩ := frequently_atTop.mp hf (max J T)
  exact ⟨j,y,by omega,hc,hw.earlier (by omega)⟩

end Erdos195.Reef
