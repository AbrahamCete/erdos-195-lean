import Erdos195.LoadedWindow

/-!
# An exact, constant-margin phase for loaded directional intervals
-/

namespace Erdos195.Direction.Loaded

open Corner

variable {R : RelationZ} {L H a b j x : ℤ}

private theorem late (w : Loaded R L H) (h : Stripe R a j) (hj : 0 ≤ j) (hj' : j < 2)
    (ha : L+2*width ≤ a) (ha' : a ≤ L+2*width+256)
    (hx : L+10*width ≤ x) (hu : x+1+width ≤ H) (hr : R x (x+1)) : x%2 = j := by
  by_contra hn
  let z := a+(x-1-a)%4
  have hh := wide
  have hz : a ≤ z ∧ z ≤ a+3 ∧ (x+1-z)%4 = 2 ∧ z%2 = j := by unfold z; omega
  apply w.incompatible (f := fun i => z+4*i) (g := fun _ => x+1) (m := (x+1+z)/2)
  intro i hi hu'
  exact ⟨by omega,hu,by omega,by omega,by omega,
    h _ (by omega) (by omega) (by omega),by simpa using hr⟩

private theorem early (w : Loaded R L H) (h : Stripe R b j) (hj : 0 ≤ j) (hj' : j < 2)
    (hw : L+100*width ≤ H) (hb : H-3*width ≤ b) (hb' : b ≤ H-3*width+256)
    (hx : L+width ≤ x) (hu : x ≤ L+10*width) (hr : R x (x+1)) : x%2 = j := by
  by_contra hn
  let z := b+(x+1-b)%4
  have hh := wide
  have hz : b ≤ z ∧ z ≤ b+3 ∧ (z+1-x)%4 = 2 ∧ z%2 = j := by unfold z; omega
  apply w.incompatible (f := fun _ => x) (g := fun i => z+4*i+1) (m := (x+1+z)/2)
  intro i hi hu'
  exact ⟨hx,by omega,by omega,by omega,by omega,hr,
    by simpa using h (z+4*i) (by omega) (by omega) (by omega)⟩

/-- No phase change anywhere in the core. The two discarded lengths
do not grow with the size of the interval. -/
theorem signal (w : Loaded R L H) (hw : L+100*width ≤ H) :
    ∃ j : ℤ, 0 ≤ j ∧ j < 2 ∧ ∀ x : ℤ, L+width ≤ x → x+2+width ≤ H →
      (R x (x+1) ↔ x%2 = j) := by
  have hh := wide
  obtain ⟨a,j,ha,ha',hj,hj',hs⟩ :=
    stripe w.toWindow (m := L+2*width) (by omega) (by omega)
  obtain ⟨b,k,hb,hb',hk,hk',ht⟩ :=
    stripe w.toWindow (m := H-3*width) (by omega) (by omega)
  have he : k = j := by
    let z := b+(k-b)%2
    have hz : b ≤ z ∧ z ≤ b+1 ∧ z%2 = k := by unfold z; omega
    exact hz.2.2.symm.trans (w.late hs hj hj' ha ha' (by omega) (by omega)
      (ht z hz.1 (by omega) hz.2.2))
  subst k
  have fast (x : ℤ) (hx : L+width ≤ x) (hu : x+1+width ≤ H) (hr : R x (x+1)) :
      x%2 = j := by
    rcases le_total x (L+10*width) with h|h
    · exact w.early ht hj hj' hw hb hb' hx h hr
    · exact w.late hs hj hj' ha ha' h hu hr
  refine ⟨j,hj,hj',?_⟩
  intro x hx hu
  refine ⟨fast x hx (by omega),?_⟩
  intro hp
  rcases w.either (a := x) (by omega) (by decide : (0:ℤ) < 1) (by omega) with h|h
  · exact h
  have := fast (x+1) (by omega) (by omega)
    (by rwa [show x+1+1 = x+2*1 by omega])
  omega

end Erdos195.Direction.Loaded
