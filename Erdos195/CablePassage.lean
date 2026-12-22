import Erdos195.CableCover

/-! # A harmonic toll across every late cut -/

namespace Erdos195.Cable
open Finset

/-- Every unvisited site has a smaller parent. Whenever the edge
crosses the time cut, its parent must satisfy the requested predicate. -/
def Response (A : ℕ → ℕ) (u : ℝ) (Q L T : ℕ) (P : ℕ → Prop) :=
  ∀ y : ℕ, T ≤ A y → ∃ n : ℕ, L ≤ n ∧ n < y ∧ Link u Q n y ∧ (A n < T → P n)

variable {u : ℝ} {Q D L T : ℕ} {P : ℕ → Prop} {A : ℕ → ℕ}

theorem Response.path (h : Response A u Q L T P) (p : 0 ≤ u) (y : ℕ) (k : T ≤ A y) :
    ∃ n : ℕ, L ≤ n ∧ n < y ∧ A n < T ∧ P n ∧ Reach u Q n y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    obtain ⟨x,l,r,e,c⟩ := h y k
    rcases lt_or_ge (A x) T with a | b
    · exact ⟨x,l,r,a,c a,e.reach⟩
    obtain ⟨n,z,f,d,v,w⟩ := ih x r b
    exact ⟨n,z,f.trans r,d,v,w.step e p⟩

/-- The selected sources have uniformly positive harmonic mass and
all have time below T. The remote endpoints used to charge them are
not themselves counted. -/
def Mass (A : ℕ → ℕ) (Q L T : ℕ) (P : ℕ → Prop) :=
  ∃ s : Finset ℕ, (∀ i ∈ s, L ≤ i ∧ A i < T ∧ P i) ∧
    1 ≤ 4*((Q:ℝ)+1)*(∑ i ∈ s, fee P i)

theorem Response.mass (h : Response A u Q L T P) (p : 3/2 ≤ u)
    (a : Function.Injective A) (l : 8*Q+1 ≤ L) : Mass A Q L T P := by
  classical
  have v := a.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at v
  obtain ⟨N,r⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp v T)
  let D := N+1
  let s := (range (4*D)).filter fun i => L ≤ i ∧ A i < T ∧ P i
  have g : ∀ i ∈ s, L ≤ i ∧ A i < T ∧ P i := fun _ e => (mem_filter.mp e).2
  refine ⟨s,g,cover p (show 0<D by unfold D;omega) (fun i e => ?_) ?_⟩
  · obtain ⟨b,_,j⟩ := g i e
    exact ⟨by omega,by omega,j⟩
  intro y y1 y2
  obtain ⟨n,b,q,f,j,w⟩ := h.path (by linarith) y (r y (by unfold D at y1;omega))
  exact ⟨n,mem_filter.mpr ⟨mem_range.mpr (q.trans y2),b,f,j⟩,w⟩

theorem heavy (p : 3/2 ≤ u) (a : Function.Injective A)
    (v : ∀ L : ℕ, ∃ T : ℕ, Response A u Q L T P) : Heavy P := by
  intro g
  obtain ⟨M,w⟩ := g.end_price (4*((Q:ℝ)+1))
  obtain ⟨T,h⟩ := v (M+8*Q+1)
  obtain ⟨s,e,f⟩ := h.mass p a (by omega)
  exact (w s (fun i j => by have := (e i j).1;omega)).not_ge f

end Erdos195.Cable
