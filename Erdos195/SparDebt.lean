import Erdos195.SparTail

/-! # A missing angular sign forces an actual three-point demand -/

namespace Erdos195.Spar
open Erdos195.Keel Erdos195.Mast Erdos195.Boom

structure Shot (K H : ℕ) (r : ℕ → ℕ → Prop) (x y : ℕ) : Prop where
  pos : 0 < y
  wide : K*y ≤ x
  cap : x+2*(x+y) ≤ H
  fired : Threat r x y

variable {K M H V d x y : ℕ} {r : ℕ → ℕ → Prop}

theorem Shot.map (s : Shot M V (scale r d) x y) (hd : 0 < d)
    (b : V*d ≤ H) (k : K ≤ M) : Shot K H r (x*d) (y*d) := by
  refine ⟨Nat.mul_pos s.pos hd,?_,?_,?_⟩
  · rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ k).trans s.wide)
  · have := (Nat.mul_le_mul_right _ s.cap).trans b
    simpa only [add_mul,mul_assoc] using this
  have f := s.fired
  simpa only [Threat,scale,add_mul,mul_assoc] using f

theorem debt (M : ℕ) (p : 0 < M) :
    ∃ H : ℕ, 0 < H ∧ ∀ {r : ℕ → ℕ → Prop}, Track r → Safe M H r → Sorted M H r →
      ∃ x y : ℕ, Shot M H r x y := by
  obtain ⟨H,hp,n⟩ := impossible M p
  refine ⟨H,hp,?_⟩
  intro r h s b
  by_contra! no
  exact n ⟨p,h,s,b,fun u v c f => no _ _ ⟨u,v,c,f⟩⟩

/-- Single-ray version. The price M of the actual mixed threat can be
chosen independently of the opening angle K. -/
theorem ray (K M : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ {r : ℕ → ℕ → Prop}, Track r →
      (∃ x y : ℕ, Wide K x y ∧ y ≤ H ∧ r y x) ∨ ∃ x y : ℕ, Shot M H r x y := by
  obtain ⟨R,p,w⟩ := radial K
  obtain ⟨V,hv,b⟩ := debt (M+R) (by omega)
  obtain ⟨D,hd,v⟩ := w V
  refine ⟨V*D,Nat.mul_pos hv hd,?_⟩
  intro r h
  by_cases q : Safe K (V*D) r
  · have a : Sorted R V (scale r D) := v h q
    obtain ⟨x,y,s⟩ := b (scale_order h hd) (q.zoom hd le_rfl (by omega))
      (fun p e b => a p ((Nat.mul_le_mul_right _ (show R≤M+R by omega)).trans e) b)
    exact Or.inr ⟨_,_,s.map hd le_rfl (by omega)⟩
  left
  unfold Safe at q
  push Not at q
  obtain ⟨x,y,g,c,e⟩ := q
  have := g.2.1
  exact ⟨x,y,g,c,(h.total (by omega)).resolve_left e⟩

end Erdos195.Spar
