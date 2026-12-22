import Erdos195.SparSpoke

/-! # Uniform signed angular witnesses on every physical lattice -/

namespace Erdos195.Spar
open Erdos195.Keel Erdos195.Mast Erdos195.Boom

def rayAt (p : Ranking) (z d : ℤ) (i : ℕ) := p (z+d*i)

variable {p : Ranking} {d : ℤ} {s : Bool} {K M H : ℕ}

theorem rayAt.inj (h : Function.Injective p) (z : ℤ) (hd : d ≠ 0) :
    Function.Injective (rayAt p z d) := by
  intro i j e
  exact_mod_cast affine_inj h z hd e

theorem Spoke.four (g : FourFree p) {z : ℤ} (h : Spoke M H s (rayAt p z d) (rayAt p z (-d))) :
    False := by
  obtain ⟨x,y,_,_,_,a,b,c⟩ := h
  let q := fun i : ℤ => p (z+d*i)
  have f : FourFree q := affine_fourFree g z d
  have v : rayAt p z (-d) y = q (-↑y) := by
    unfold rayAt q;rw [neg_mul,mul_neg]
  have e : (↑(x+(x+y):ℕ):ℤ)=2*↑x-(-↑y) := by omega
  have u : (↑(x+2*(x+y):ℕ):ℤ)=3*↑x-2*(-↑y) := by omega
  rw [v] at a
  change Sign s (q (-↑y)) (q ↑x) at a
  change Sign s (q ↑x) (q ↑(x+(x+y):ℕ)) at b
  change Sign s (q ↑(x+(x+y):ℕ)) (q ↑(x+2*(x+y):ℕ)) at c
  rw [e] at b c
  rw [u] at c
  cases s
  · have j := f _ _ c
    rw [show (2*(2*(x:ℤ)-(-↑y))-(3*↑x-2*(-↑y)))=↑x by omega,
      show 3*(2*(x:ℤ)-(-↑y))-2*(3*↑x-2*(-↑y))= -↑y by omega] at j
    exact j b a
  exact f _ _ a b c

/-- The witness may choose its spatial ray, but the temporal sign and
the centre and mesh of the chart are all prescribed. -/
theorem grid (K : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ {p : Ranking}, Function.Injective p → FourFree p →
      ∀ (z d : ℤ), d ≠ 0 → ∀ s : Bool,
        Cone K H s (rayAt p z d) ∨ Cone K H s (rayAt p z (-d)) := by
  obtain ⟨H,hp,w⟩ := spoke K 1
  refine ⟨H,hp,?_⟩
  intro p h g z d e s
  rcases w (rayAt.inj h z e) (rayAt.inj h z (neg_ne_zero.mpr e)) s with a|b|a|b
  · exact Or.inl a
  · exact Or.inr b
  · exact False.elim (a.four g)
  exact False.elim (Spoke.four (d := -d) (M := 1) (H := H) (s := s) (z := z) g
    (by simpa only [neg_neg] using b))

theorem permutation (K : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ f : ℕ ≃ ℤ, HasMonotoneAP f 4 ∨
      ∀ (z d : ℤ), d ≠ 0 → ∀ s : Bool,
        Cone K H s (rayAt f.symm z d) ∨ Cone K H s (rayAt f.symm z (-d)) := by
  obtain ⟨H,hp,w⟩ := grid K
  exact ⟨H,hp,fun f => or_iff_not_imp_left.mpr
    (fun h => w f.symm.injective ((fourFree_iff f).mpr h))⟩

end Erdos195.Spar
