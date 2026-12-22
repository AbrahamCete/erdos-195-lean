import Erdos195.KeelOverlap

/-! # A finite obstruction to uniform near-doubling comparisons -/

namespace Erdos195.Keel

variable {K A B C : ℕ}

theorem Cone.backward (h : Cone K A B C) :
    ∃ c d : ℕ, 0 < c ∧ c < d ∧ d ≤ 2*c ∧ Forces K d c := by
  obtain ⟨n,hn,hs⟩ := stretch h.left h.pos (K+1)
  have ha := h.pos
  have hb := h.left
  have hab : Near K A B := h.inside ha
    (by rw [mul_comm]) (by rw [mul_comm C];exact Nat.mul_le_mul_left _ h.span.le)
  let a := A^n
  let b := B^n
  have x : 0 < a := by unfold a;positivity
  have y : a < b := Nat.pow_lt_pow_left hb hn.ne'
  have r : K*a < b := lt_of_le_of_lt (by gcongr;omega) hs
  have low : Forces K a b := hab.forces.pow ha (ha.trans hb) hn
  have high : Near K b (2*b-a) := by
    refine ⟨by omega,by omega,?_⟩
    rwa [show 2*b-(2*b-a)=a by omega]
  exact ⟨2*b-a,3*b-2*a,by omega,by omega,by omega,
    low.reflect high.forces y (by omega) (by omega)⟩

theorem Cone.resonance (h : Cone K A B C) :
    ∃ N, ∀ {r}, Chart r → ¬ Uniform K N r := by
  obtain ⟨c,d,hc,hd,hu,w⟩ := h.backward
  obtain ⟨m,hm,q⟩ := overlap h hc hd hu
  obtain ⟨_,_,N,f⟩ := q.together (w.pow (hc.trans hd) hc hm)
  exact ⟨N,fun v u => v.asymm (f v u).1 (f v u).2⟩

/-- All four and all pair tests are internal to a dilated finite window.
A chart need not have order type omega. -/
theorem window (K : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ {r}, Chart r → ∃ a b, Near K a b ∧ b ≤ N ∧ r b a := by
  have c : Cone K (2*K+3) (4*K+4) (4*K+5) := by
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    rw [show 2*(2*K+3)-(4*K+4)=2 by omega]
    omega
  obtain ⟨N,v⟩ := c.resonance
  refine ⟨N+1,by omega,fun h => ?_⟩
  by_contra! e
  apply v h
  intro a b hab hi
  exact (h.total hab.1.ne).resolve_right (e a b hab (by omega))

end Erdos195.Keel
