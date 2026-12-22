import Erdos195.HelmPort

/-! # A supply of arbitrarily distant quiet anchors at one price -/

namespace Erdos195.Helm
open Erdos195.Keel Erdos195.Mast Erdos195.RayMerge

variable {A B : Ray} {M T : ℕ}

def Early (B : Ray) (e : ℕ) := ∀ j : ℕ, e < j → B (2*e) < B (2*j)

theorem early (h : Function.Injective B) (N : ℕ) : ∃ e, N ≤ e ∧ Early B e := by
  classical
  have v : ∃ t : ℕ, ∃ e : ℕ, N ≤ e ∧ B (2*e) = t := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨e,g,a⟩ := Nat.find_spec v
  refine ⟨e,g,fun j l => ?_⟩
  apply lt_of_le_of_ne _ (h.ne (by omega))
  rw [a]
  exact Nat.find_min' v ⟨j,by omega,rfl⟩

/-- At every sufficiently distant even suffix minimum, a reversed
doubling on A yields an outgoing 2+2 arrow from B at bounded cost. -/
theorem Port.price (p : Port M T A B) :
    ∃ C, 0 < C ∧ ∀ e : ℕ, T < e → Early B e →
      ∃ x : ℕ, e ≤ x ∧ M*x ≤ C*e ∧ Ahead B A (2*e) x ∧ Rest A e (C*e) := by
  obtain ⟨H,z,u⟩ := reverse M p.pos
  have mp := p.pos
  refine ⟨M*(6*H),by positivity,fun e b h => ?_⟩
  have ep : 0 < e := by omega
  have k : 2+2*e+T ≤ 6*e := by omega
  obtain ⟨j,jp,c,drop⟩ := u p.clean p.ha p.far (show 1+2*e < 6*e by omega) (by omega)
  have f (i : ℕ) (hi : 0 < i) : B (2*e) < B (2*e+6*e*i) := by
    rw [show 2*e+6*e*i=2*(e+3*e*i) by ring]
    exact h _ (Nat.lt_add_of_pos_right (by positivity))
  have a := arrow k f jp drop
  have w := Nat.le_mul_of_pos_right (6*e) jp
  have price : M*(6*e*j-(1+2*e)) ≤ M*(6*H)*e := by
    rw [show M*(6*H)*e=M*(6*e*H) by ring]
    exact Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans (by gcongr))
  exact ⟨_,by omega,price,a,(p.block a (by omega)).mono price⟩

/-- No positive logarithmic density of the cheap anchors is required. -/
structure Moor (A : Ray) : Prop where
  fixed : ∀ e : ℕ, ∃ L, Rest A e L
  cheap : ∃ C, 0 < C ∧ ∀ N : ℕ, ∃ e : ℕ, N ≤ e ∧ Rest A e (C*e)

theorem Port.moor (p : Port M T A B) : Moor A := by
  obtain ⟨C,c,k⟩ := p.price
  refine ⟨p.fixed,C,c,fun N => ?_⟩
  obtain ⟨e,b,h⟩ := early p.hb (N+T+1)
  obtain ⟨_,_,_,_,r⟩ := k e (by omega) h
  exact ⟨e,by omega,r⟩

end Erdos195.Helm
