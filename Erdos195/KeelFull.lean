import Erdos195.KeelWave

/-! # Unconditional angular obstruction on the original merge clocks -/

namespace Erdos195.Keel

open Erdos195.RayMerge Finset

/-- At every large enough scale with simultaneous deletions.
The output predicate describes the rank test at the opposite endpoint. -/
def Law (K N : ℕ) (A : Ray) (P : ℕ → ℕ → Prop) :=
  ∀ (D m : ℕ) (E F W : Finset ℕ), 0 < m →
    2*(N+1)^2*m+(E.card+F.card) ≤ D → 2*(N+1)^2*m+W.card ≤ D →
      Bank K N D m E F W (fun x y => Out A x y ∧ P x y) ∨ Bank K N D m E F W (Turn A)

variable {A B : Ray} {K N : ℕ} {p : Ranking}

theorem covers.law (f : covers K N) (hn : 0 < N)
    (ha : Function.Injective A) (ca : RayMerge.Clean A) {P : ℕ → ℕ → Prop}
    (h : ∀ x y, Out A x y → P x y) : Law K N A P := by
  intro D m E F W hm e w
  exact Or.imp_left (fun b => b.mono fun x y q => ⟨q,h x y q⟩) (f.wave hn ha ca hm e w)

theorem shield (K : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ {A B : Ray},
      Function.Injective A → RayMerge.Clean A → NoCross A B →
      Law K N A (fun x y => Ahead A B x y ∧ ¬RayMerge.Demand B A y x) := by
  obtain ⟨N,hn,f⟩ := finite K
  exact ⟨N,hn,fun ha ca v => f.law hn ha ca fun _ _ q => ⟨q.ahead _,q.opened v⟩⟩

theorem covers.ranking (f : covers K N) (hn : 0 < N)
    (hp : Function.Injective p) (h4 : FourFree p) :
    Law K N (right p) (fun x y => right p x < left p y) :=
  f.law hn (right_inj hp) (RayMerge.clean h4) fun _ _ q => leads hp h4 _ _ (q.ahead _)

theorem permutation (K : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ f : ℕ ≃ ℤ, HasMonotoneAP f 4 ∨ ∀ r d : ℤ, d ≠ 0 →
      let q := fun i => f.symm (r+d*i)
      Law K N (right q) (fun x y => right q x < left q y) := by
  obtain ⟨N,hn,h⟩ := finite K
  refine ⟨N,hn,fun f => or_iff_not_imp_left.mpr ?_⟩
  intro h4 r d hd
  exact h.ranking hn (affine_inj f.symm.injective r hd)
    (affine_fourFree ((fourFree_iff f).mpr h4) r d)

end Erdos195.Keel
