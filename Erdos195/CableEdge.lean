import Erdos195.CableBasis

/-! # A fixed offset carries a divergent harmonic series of exact rises -/

namespace Erdos195.Cable
open Finset

variable {A : ℕ → ℕ} {k q n m Q L T : ℕ} {s : Finset ℕ}

theorem Response.weaken {u : ℝ} {P R : ℕ → Prop} (h : Response A u Q L T P)
    (j : ∀ i, P i → R i) : Response A u Q L T R := by
  intro y f
  obtain ⟨i,p,b,t,l⟩ := h y f
  exact ⟨i,p,b,t,fun g => j i (l g)⟩

/-- At every sufficiently late prescribed time there is positive
harmonic mass of edges actually straddling this cut. -/
theorem Basis.mass (g : Basis k s) (a : 0 < k) (b : k ≤ 2)
    (h : Function.Injective A) (L : ℕ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      Mass A (s.sup id) L T (fun n => ∃ q ∈ s, Pulse A k q T n) := by
  obtain ⟨V,u⟩ := g.response (A := A) a b (L+8*s.sup id+1)
  refine ⟨V,fun T t => ?_⟩
  obtain ⟨w,z,v⟩ := (u _ t).mass (steep a b) h (by omega)
  exact ⟨w,fun i e => ⟨by have := (z i e).1;omega,(z i e).2⟩,v⟩

theorem pulse_edge (a : 0 < k) (h : Heavy (fun n => ∃ T, Pulse A k q T n)) :
    Heavy (Edge A k q) := by
  apply (h.late 1).push (fun i t => k*t = i+q) (by intros;omega) (q+1)
  rintro i ⟨p,T,t,w,e,l,b⟩
  have v := Nat.le_mul_of_pos_left t a
  have u := Nat.le_mul_of_pos_right q p
  refine ⟨t,e,by omega,by rw [add_mul,one_mul];omega,w,?_⟩
  rw [add_mul,one_mul,e,Nat.add_sub_cancel,show i+q+t-q=i+t by omega]
  exact l.trans_le b

/-- The selected offset may depend on the clock, but is fixed before
taking any limit. Only injectivity into the naturals is needed. -/
theorem Basis.edge (g : Basis k s) (a : 0 < k) (b : k ≤ 2) (h : Function.Injective A) :
    ∃ q ∈ s, Heavy (Edge A k q) := by
  by_contra! no
  have v (q : ℕ) (u : q ∈ s) : Thin (fun n => ∃ T, Pulse A k q T n) :=
    Classical.byContradiction fun z => no q u (pulse_edge a z)
  apply heavy (steep a b) h (Q := s.sup id) _ (Thin.union s _ v)
  intro L
  obtain ⟨T,w⟩ := g.response (A := A) a b L
  refine ⟨T,(w T le_rfl).weaken ?_⟩
  rintro i ⟨q,b,u⟩
  exact ⟨q,b,T,u⟩

end Erdos195.Cable
