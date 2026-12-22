import Erdos195.RivetBay

/-!
# Two successive island batches already force the opposing demand

Unlike a test of the actual alternating schedule, the conclusion
compares only sites of the same sign. The large terminal pool and
the opposite two-bit lane cannot be resolved by a different merge.
-/

namespace Erdos195.Rivet

open Island Ray

variable {s r v : State} {K J : ℕ} {a b c d : ℤ}

private theorem recent (h : Round s r K)
    (u : r.t.revTape.Seen a) (w : r.t.revTape.Seen b)
    (x : s.M < a) (y : s.M < b)
    (q : code (select s.t s.e K) a < code (select s.t s.e K) b) :
    r.t.revTape.p a < r.t.revTape.p b := by
  obtain ⟨_,t⟩ := h.batch
  exact (t.sorted _ _ u (fun f => by have := s.bound _ f; omega)
    w (fun f => by have := s.bound _ f; omega)).mpr q

private theorem behind (h : Round s r K) (g : Round r v J)
    (u : c < -(s.M:ℤ)) (w : d < -(s.M:ℤ))
    (x : -(3*(r.M:ℤ)+3) ≤ c) (y : -(3*(r.M:ℤ)+3) ≤ d)
    (q : code (select r.t r.e J) (rev c) < code (select r.t r.e J) (rev d)) :
    v.t.p c < v.t.p d := by
  obtain ⟨_,t⟩ := g.batch
  have outside (z : ℤ) (i : z < -(s.M:ℤ)) : ¬r.t.revTape.Seen z := by
    intro o
    have := h.fresh o (fun f => by have := s.bound _ f; omega)
    omega
  have u' := g.cover (rev c) (by unfold rev; omega) (by unfold rev; omega)
  have w' := g.cover (rev d) (by unfold rev; omega) (by unfold rev; omega)
  simpa using (t.sorted _ _ u' (outside _ u) w' (outside _ w)).mpr q

/-- The order on the high split is preserved in signed coordinates;
the two low splits will instead be reversed. -/
private theorem high (h : Round s r K) (g : Round r v J)
    (q : Wins (select s.t s.e K) K c d) :
    code (select r.t r.e J) (rev c) < code (select r.t r.e J) (rev d) := by
  have l : K < J := by have := h.jump; have := g.large; omega
  apply (q.1.mirror.congr (select_low _ _ l).1).mpr
  rw [h.key]
  exact q.1.symm.dual_lt (q.1.turn (by intro x; simp [update]) q.2)

/-- The signed obstruction on the finite tape. In particular x and
w can be kept completely outside the old tape. -/
theorem lock (h : Round s r K) (g : Round r v J) (hm : 9 ≤ s.M) :
    ∃ b c x w, (s.M:ℤ) < b ∧ c < -(s.M:ℤ) ∧ (s.M:ℤ) < x ∧
      w < -(s.M:ℤ) ∧ Hook v.t.p b c x w := by
  obtain ⟨b,c,f⟩ := fault h hm
  obtain ⟨x,w,l,k,i,j,hb,hc,hw⟩ := lanes f.quick f.swift s.M r.M
  have u := f.big
  have y := f.out
  have z := r.bound' _ f.outer
  have m := r.bound' _ (h.cover (3*s.M+2) (by omega) (by omega))
  have g' : Grows r.t.revTape v.t := by simpa using g.grows.revTape
  have edge : 1 < K := by have := h.large; omega
  have hx := h.cover x (by omega) (by omega)
  refine ⟨b,c,x,w,u,by omega,l,by omega,by omega,by omega,by omega,by omega,
    g'.lt (recent h f.outer f.seen (by omega) u f.jump.2),
    g'.lt (recent h f.seen hx u l hb.2),g'.lt ?_,?_,?_,?_⟩
  · have no : ¬ r.t.revTape.Seen (2*x-w) := fun v => by
      have := r.bound' _ v
      omega
    exact lt_of_lt_of_le hx (not_lt.mp no)
  · exact behind h g (by omega) (by omega) (by omega) (by omega)
      (hw.reverse (h.persists g edge))
  · exact behind h g (by omega) (by omega) (by omega) (by omega)
      (hc.reverse (h.persists g (by omega)))
  · exact behind h g (by omega) (by omega) (by omega) (by omega)
      (high h g f.turn)

end Erdos195.Rivet
