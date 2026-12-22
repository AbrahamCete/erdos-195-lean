import Erdos195.SparRanks

/-! # A forbidden rectangle or the requested sign above three -/

namespace Erdos195.Spar
open Erdos195.Keel Erdos195.Mast Erdos195.Boom

open Erdos195.RayMerge

variable {A B : Ray} {s : Bool} {K H M x y u v d z : ℕ}

theorem nest_block (g : NoCross A B) (p : z < d) (m : 0 < M)
    (n : Nest M H (view (fun i => A (nearSite d z i)) s)
      (view (fun i => B (farSite d z i)) s) x y u v) : False := by
  have yp := n.outer.pos
  have up := n.inner.pos
  have xp := (Nat.mul_pos m yp).trans_le n.outer.wide
  have vp := (Nat.mul_pos m up).trans_le n.inner.wide
  have a := sign n.one up xp
  have b := sign n.two yp vp
  obtain ⟨w,e⟩ := nearThreat n.outer.fired p xp yp
  obtain ⟨q,f⟩ := farThreat n.inner.fired p up vp
  cases s <;> simp only [Sign,Bool.false_eq_true,↓reduceIte] at a b w e q f
  · refine g _ _ _ _ a.le b.le (Or.inl ⟨w,e⟩) ?_
    unfold Ahead
    dsimp only
    rw [add_comm (farSite ..) (nearSite ..)]
    exact Or.inl ⟨q,f⟩
  refine g _ _ _ _ a.le b.le (Or.inr (Or.inr ⟨f,q⟩)) ?_
  unfold Ahead
  dsimp only
  rw [add_comm (farSite ..) (nearSite ..)]
  exact Or.inr (Or.inr ⟨e,w⟩)

def Test (K H d z : ℕ) (A B : Ray) (s : Bool) :=
  ∃ x y : ℕ, Wide K x y ∧ y ≤ H ∧
    (Sign s (A (nearSite d z x)) (A (nearSite d z y)) ∨
     Sign s (B (farSite d z x)) (B (farSite d z y)))

theorem broken {F : Ray} (h : Break K H (view F s)) :
    ∃ x y : ℕ, Wide K x y ∧ y ≤ H ∧ Sign s (F x) (F y) := by
  obtain ⟨x,y,g,b,c⟩ := h
  have := g.2.1
  exact ⟨x,y,g,b,sign c (by omega) g.1⟩

/-- No internal four-avoidance hypotheses. For every mesh and residue
each requested sign occurs on at least one of the two opposite rays. -/
theorem pair (K : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ {A B : Ray},
      Function.Injective A → Function.Injective B → NoCross A B →
      ∀ (s : Bool) (d z : ℕ), z < d → Test K H d z A B s := by
  obtain ⟨H,hp,w⟩ := duel K 2
  refine ⟨H,hp,?_⟩
  intro A B ha hb g s d z e
  rcases w (nearView ha (by omega : 0<d) z s) (farView hb e s) with a|b|⟨x,y,u,v,n⟩
  · obtain ⟨x,y,l,c,t⟩ := broken a
    exact ⟨x,y,l,c,Or.inl t⟩
  · obtain ⟨x,y,l,c,t⟩ := broken b
    exact ⟨x,y,l,c,Or.inr t⟩
  exact False.elim (nest_block g e (by decide) n)

end Erdos195.Spar
