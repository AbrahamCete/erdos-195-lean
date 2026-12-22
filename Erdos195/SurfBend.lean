import Erdos195.SurfPull

/-! # Four incoming records cannot occupy all four classes

This is a two-level version of Rill's switch argument. Only the
indicated two tests are required; nothing below the tested bits is
used. The underlying row may be arbitrarily wide.
-/

namespace Erdos195.Surf
open Rill

variable {R : RelationZ} {m a b r x y : ℤ}

structure Fork (R : RelationZ) (m : ℤ) : Prop where
  top : Rules R (2*m)
  below : ∀ r : ℤ, Bit r → Rules (Rill.Sub R r 2) m

theorem Fork.rev (h : Fork R m) : Fork (Rev R (2*m)) m where
  top := h.top.rev
  below := by
    intro r hr
    have hh := (h.below (1-r) (by unfold Bit at *;omega)).rev
    have he : Rill.Sub (Rev R (2*m)) r 2 = Rev (Rill.Sub R (1-r) 2) m := by
      funext x y;simp only [Rev,Rill.Sub];ring_nf
    rwa [he]

private theorem mixed (v : Rules R m) (hx : 0 ≤ x) (hb : x < m) (hy : 0 ≤ y)
    (hu : y < m) (h₁ : Nimble R x) (h₂ : Nimble R y) (hne : x%2 ≠ y%2) :
    ∃ a : ℤ, 0 ≤ a ∧ a < m ∧ Jump R a 1 := by
  rcases lt_or_ge x y with h|h
  · obtain ⟨a,ha,ha',hj⟩ := v.between hx hu h h₁ h₂ hne
    exact ⟨a,by omega,by omega,hj⟩
  obtain ⟨a,ha,ha',hj⟩ := v.between hy hb (by omega) h₂ h₁ (by omega)
  exact ⟨a,by omega,by omega,hj⟩

private theorem fixed (v : Fork R m) (ha : 0 ≤ a) (hu : a < 2*m) (hj : Jump R a 1)
    (hb : b=a/2-1 ∨ b=a/2) (hk : Jump (Rill.Sub R (a%2) 2) b 1)
    (hx : 0 ≤ x) (ht : x < 2*m) (hne : Nimble R x) (hs : ¬ R (x-2) x)
    (he : x%2=a%2) : x/2%2=b%2 := by
  have hh : x ≤ a+1 := le_of_not_gt fun h =>
    v.top.after (by omega) hu hj ht h hne he
  have hi := v.top.before (by omega) hu hj hx hh hne
  have hl := v.below (a%2) (by unfold Bit;omega)
  apply (hl.before (by omega : -2 ≤ b) (by omega) hk (by omega : 0 ≤ x/2) (by omega) _).2
  unfold Nimble Rill.Sub
  rwa [show a%2+2*(x/2-1)=x-2 by omega,show a%2+2*(x/2)=x by omega]

/-- Two nested missing incoming edges do not occur in all four residues. -/
theorem Fork.hole (v : Fork R m) (h : ∀ j : ℤ, 0 ≤ j → j < 4 →
    ∃ x : ℤ, 0 ≤ x ∧ x < 2*m ∧ x%4=j ∧ Nimble R x ∧ ¬ R (x-2) x) : False := by
  obtain ⟨x,hx,hb,he,h₁,_⟩ := h 0 (by decide) (by decide)
  obtain ⟨y,hy,ht,hg,h₂,_⟩ := h 1 (by decide) (by decide)
  obtain ⟨a,ha,hu,hj⟩ := mixed v.top hx hb hy ht h₁ h₂ (by omega)
  obtain ⟨b,hb,hk⟩ := jump_down (v.top.carry (by omega) hu hj)
  obtain ⟨z,hz,hz',hp,hn,hs⟩ := h (a%2+2*(1-b%2)) (by omega) (by omega)
  have := fixed v ha hu hj hb hk hz hz' hn hs (by omega)
  omega

end Erdos195.Surf
