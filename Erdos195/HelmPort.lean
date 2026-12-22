import Erdos195.HelmShift

/-! # Two-plus-two arrows indexed by temporal minima -/

namespace Erdos195.Helm
open Erdos195.Keel Erdos195.Mast Erdos195.RayMerge

open Erdos195.Spar

/-- No outward 1+3 arrow to B(2e) at or beyond height L. -/
def Rest (A : Ray) (e L : ℕ) :=
  ∀ x : ℕ, L ≤ x → ¬ Threat (fun i j => A i < A j) x (1+2*e)

/-- The only assumptions about B are properness and compatibility. -/
structure Port (M T : ℕ) (A B : Ray) : Prop where
  pos : 0 < M
  clean : OneWay A
  ha : Function.Injective A
  hb : Function.Injective B
  far : Far M T A
  compat : NoCross A B

variable {A B : Ray} {M T e L d x : ℕ}

theorem Rest.mono (h : Rest A e L) (le : L ≤ x) : Rest A e x :=
  fun i a => h i (le.trans a)

theorem Port.block (p : Port M T A B) (a : Ahead B A (2*e) x) (t : T ≤ x) :
    Rest A e (M*x) := by
  intro u h b
  apply p.compat x u (2*e) (2*e) (p.far t h).le le_rfl _ a
  unfold Ahead
  dsimp only
  rw [show u+2*e+1=u+(1+2*e) by omega]
  exact Or.inl b

/-- The arrow is 2+2, and its far endpoint on the second ray is exactly
2e+d*j. The even-mesh case therefore tests minima on the even subray. -/
theorem arrow (cost : 2+2*e+T ≤ d)
    (rise : ∀ j : ℕ, 0 < j → B (2*e) < B (2*e+d*j))
    {j : ℕ} (jp : 0 < j) (drop : A (2*d*j-(1+2*e)) < A (d*j-(1+2*e))) :
    Ahead B A (2*e) (d*j-(1+2*e)) := by
  have large := Nat.le_mul_of_pos_right d jp
  unfold Ahead
  dsimp only
  rw [show 2*e+(d*j-(1+2*e))+1=d*j by omega]
  refine Or.inr (Or.inl ⟨rise j jp,?_⟩)
  rwa [show d*j-(1+2*e)+d*j=2*d*j-(1+2*e) by rw [mul_assoc];omega]

/-- Every fixed exterior predecessor eventually stops receiving threats. -/
theorem Port.fixed (p : Port M T A B) (e : ℕ) : ∃ L, Rest A e L := by
  have v := p.hb.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at v
  obtain ⟨N,r⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp v (B (2*e)+1))
  let d := N+2+2*e+T
  have k : 2+2*e+T ≤ d := by unfold d;omega
  obtain ⟨_,_,u⟩ := reverse M p.pos
  obtain ⟨j,jp,_,drop⟩ := u p.clean p.ha p.far
    (show 1+2*e < d by omega) (by omega)
  have f (i : ℕ) (hi : 0 < i) : B (2*e) < B (2*e+d*i) := by
    exact r _ ((show N ≤ d by unfold d;omega).trans
      ((Nat.le_mul_of_pos_right d hi).trans (by omega)))
  have large := Nat.le_mul_of_pos_right d jp
  exact ⟨_,p.block (arrow k f jp drop) (by omega)⟩

end Erdos195.Helm
