import Erdos195.CraneRelay

/-! # A harmonic toll for delayed ternary forks -/

namespace Erdos195.Crane
open Erdos195.Cable Finset

variable {s : Finset ℕ} {j : ℕ} {A : ℕ → ℕ}

/-- A price for every late prescribed cut, including gaps in the live mask. -/
theorem toll (a : Start s) (b : Split s (j+1)) (h : Function.Injective A) (L : ℕ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → Mass A (s.sup id+2*3^(j+1)) L T
      (fun n => ∃ q ∈ s, Pulse A 2 q T n) := by
  obtain ⟨f,g⟩ := retraction a (j+1)
  let Q := s.sup id+2*3^(j+1)
  obtain ⟨T₀,u⟩ := response a b g A (L+8*Q+1)
  refine ⟨T₀,fun T l => ?_⟩
  have v := (u _ l).weaken (R := fun n => ∃ q ∈ s, Pulse A 2 q T n) fun _ w => w.2
  obtain ⟨r,z,t⟩ := v.mass (steep (by decide) le_rfl) (g.inj h) (by unfold Q;omega)
  refine ⟨r,?_,t⟩
  intro i e
  obtain ⟨w,_,x,y⟩ := z i e
  refine ⟨by omega,?_,x,y⟩
  obtain ⟨_,_,_,l,_⟩ := y.2
  exact l

theorem edge (a : Start s) (b : Split s (j+1)) (h : Function.Injective A) :
    ∃ q ∈ s, Heavy (Edge A 2 q) := by
  obtain ⟨f,g⟩ := retraction a (j+1)
  by_contra! no
  have v (q : ℕ) (u : q ∈ s) : Thin (fun n => ∃ T, Pulse A 2 q T n) :=
    Classical.byContradiction fun z => no q u (pulse_edge (by decide) z)
  apply Cable.heavy (steep (by decide : 0<2) le_rfl) (g.inj h)
    (Q := s.sup id+2*3^(j+1)) _ (Thin.union s _ v)
  intro L
  obtain ⟨T,w⟩ := response a b g A L
  refine ⟨T*3^(j+1),(w T le_rfl).weaken ?_⟩
  rintro i ⟨_,q,o,r⟩
  exact ⟨q,o,T,r⟩

end Erdos195.Crane
