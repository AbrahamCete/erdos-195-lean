import Erdos195.CornerSlots

/-!
# Four simultaneous perturbations of the three launch sites

Moving z by 16 and x by 12 fixes the middle site 3z-4x. The
corresponding landing sites move by 48, 4 and 28.
-/

namespace Erdos195.Corner

open Direction

/-- All the local hypotheses. The three long range comparisons still
have to be proved from these launch sites. -/
structure Launch (R : RelationZ) (t l r u x z : ℤ) : Prop
    extends Admissible t l r u x z where
  lower₁ : t+width ≤ 2*z+3*u
  lower₂ : t+width ≤ 3*z-4*x
  lower₃ : t+width ≤ 2*z+u-2*x
  upper₁ : 3*z+4*u+width < 2*t+r
  upper₂ : 4*z-5*x+width < 2*t+r
  upper₃ : 4*z+2*u-3*x+width < 2*t+r
  odd₁ : (z+u)%2 = 1
  even₂ : (z-x)%4 = 2
  odd₃ : (2*z+u-x)%2 = 1
  rise₁ : R (2*z+3*u) (2*z+3*u+1)
  rise₂ : R (3*z-4*x) (3*z-4*x+2)
  rise₃ : R (2*z+u-2*x) (2*z+u-2*x+1)

variable {R : RelationZ} {a b j t l r u x z : ℤ}

private theorem choose (w : Window R t (2*t+r-1)) (ht : 512*width ≤ t)
    (hr : 256*width ≤ r) (ha : width ≤ a) (hab : 5*a ≤ b) (hb : b ≤ 65*width)
    (hj : 0 ≤ j) (hj' : j < 2) :
    ∃ u x z : ℤ, b-a-3 ≤ 4*u ∧ 4*u ≤ b-a+4 ∧ u%2 = j ∧
      t+a+62+u ≤ 2*z ∧ 2*z ≤ t+a+70+u ∧
      u ≤ x ∧ x ≤ u+5 ∧ (z-x)%4 = 2 ∧ (z+u)%2 = 1 ∧
      R (3*z-4*x) (3*z-4*x+2) := by
  let k := (b-a)/4
  let u := k+(j-k)%2
  have hu : b-a-3 ≤ 4*u ∧ 4*u ≤ b-a+4 ∧ u%2 = j := by unfold u k; omega
  let m := (t+a+64+u)/2
  let z := m+(1-u-m)%2
  have hz : t+a+62+u ≤ 2*z ∧ 2*z ≤ t+a+66+u ∧ (z+u)%2 = 1 := by unfold z m; omega
  let x := u+(z-u-2)%4
  have hx : u ≤ x ∧ x ≤ u+3 ∧ (z-x)%4 = 2 := by unfold x; omega
  have hw := wide
  rcases w.either (a := 3*z-4*x-2) (by omega) (by decide : (0:ℤ) < 2) (by omega) with e|e
  · refine ⟨u,x+2,z+2,hu.1,hu.2.1,hu.2.2,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    rwa [show 3*(z+2)-4*(x+2) = 3*z-4*x-2 by ring]
  · refine ⟨u,x,z,hu.1,hu.2.1,hu.2.2,hz.1,by omega,hx.1,by omega,hx.2.2,hz.2.2,?_⟩
    rwa [show 3*z-4*x-2+2 = 3*z-4*x by omega,show 3*z-4*x-2+2*2 = 3*z-4*x+2 by omega] at e

set_option maxHeartbeats 600000 in
private theorem perturb (ht : 512*width ≤ t) (hl : 256*width ≤ l) (hr : 256*width ≤ r)
    (ha : width ≤ a) (hab : 5*a ≤ b) (hb : b ≤ 65*width)
    (h₁ : Stripe R (t+a) j) (h₂ : Stripe R (t+b) j)
    (hu : b-a-3 ≤ 4*u) (hu' : 4*u ≤ b-a+4) (hj : u%2 = j)
    (hz : t+a+62+u ≤ 2*z) (hz' : 2*z ≤ t+a+70+u)
    (hx : u ≤ x) (hx' : x ≤ u+5) (he : (z-x)%4 = 2) (ho : (z+u)%2 = 1)
    (hs : R (3*z-4*x) (3*z-4*x+2)) (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 3) :
    Launch R t l r u (x+12*i) (z+16*i) := by
  have hh := wide
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · constructor <;> omega
  all_goals first | omega | skip
  · exact h₂ _ (by omega) (by omega) (by omega)
  · rwa [show 3*(z+16*i)-4*(x+12*i) = 3*z-4*x by ring]
  · exact h₁ _ (by omega) (by omega) (by omega)

theorem launches (w : Window R t (2*t+r-1)) (ht : 512*width ≤ t)
    (hl : 256*width ≤ l) (hr : 256*width ≤ r) :
    ∃ u x z : ℤ, ∀ i : ℤ, 0 ≤ i → i ≤ 3 → Launch R t l r u (x+12*i) (z+16*i) := by
  obtain ⟨a,b,j,ha,hab,hb,hj,hj',h₁,h₂⟩ := slots w ht hr
  obtain ⟨u,x,z,hu,hu',hp,hz,hz',hx,hx',he,ho,hs⟩ := choose w ht hr ha hab hb hj hj'
  exact ⟨u,x,z,perturb ht hl hr ha hab hb h₁ h₂ hu hu' hp hz hz' hx hx' he ho hs⟩

end Erdos195.Corner
