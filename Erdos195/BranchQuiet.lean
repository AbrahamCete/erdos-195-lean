import Erdos195.BranchCrash

/-! # The priced exclusion rules out every storm -/

namespace Erdos195.Branch
open Beacon Chord Surge Tide

variable {p : Ranking} {M : Budget}

/-- The mesh divisor in the exclusion is crucial here. Even after an
arbitrarily deep fixed zoom, the local constant does not deteriorate. -/
theorem Deny.local_bound (h : Deny p M) (k : ℕ) (r : ℤ) :
    ¬∀ L : ℤ, ∃ x d : ℤ, L ≤ x ∧ 0 < d ∧ d*d ≤ 4*10^18*x ∧ Desc (zoom p k r) x d := by
  intro g
  obtain ⟨x,d,hx,hd,hc,he⟩ := g (max (fee M k-r) (max 1 (-2*r)))
  let q : ℤ := 2^k
  have hq : 1 ≤ q := Grid.step
  have := le_mul_of_one_le_left (show 0 ≤ x by omega) hq
  have hp : 0 < q*x+r := by omega
  apply h k (q*x+r) (q*d) (by rw [abs_of_pos hp];omega) (mul_pos hp (by positivity))
    (dvd_mul_right _ _) _ _
  · rw [abs_of_pos hp]
    have := mul_le_mul_of_nonneg_left hc (mul_self_nonneg q)
    have := mul_le_mul_of_nonneg_left (show q*x ≤ 2*(q*x+r) by omega) (by omega : 0 ≤ q)
    change q*d*(q*d) ≤ 10^21*q*(q*x+r)
    linarith [show 0 < q*(q*x+r) by positivity]
  · change p (q*(x+2*d)+r) < p (q*(x+d)+r) ∧ p (q*(x+d)+r) < p (q*x+r) at he
    rwa [show q*(x+2*d)+r=q*x+r+2*(q*d) by ring,show q*(x+d)+r=q*x+r+q*d by ring] at he

theorem Deny.calm (h : Deny p M) (hp : Function.Injective p) (h4 : FourFree p) : Calm p := by
  refine (calm_or_storm hp).resolve_right ?_
  rintro ⟨k,r,⟨j,s,h'|h'⟩|h'⟩
  · apply h.local_bound (k+j) (2^k*s+r)
    rw [show zoom p (k+j) (2^k*s+r) = zoom (zoom p k r) j s by
      funext x; unfold zoom; congr 1;rw [pow_add];ring]
    apply Flare.recurrent_bound (zoom_inj (zoom_inj hp _ _) _ _)
      (((global_tail h4).sub _ _).sub _ _)
    intro L
    obtain ⟨x,hx,hr,he⟩ := h' (2^j*L+s)
    have hh := Int.emod_add_mul_ediv x (2^j)
    rw [hr] at hh
    let i := x/2^j
    have hd : (0:ℤ) < 2^j := by positivity
    have ht : 2^j*i+s=x := by unfold i;omega
    refine ⟨i,Int.le_of_mul_le_mul_left (by omega) hd,?_⟩
    unfold Asc
    simp only [zoom,ht,show 2^j*(i+1)+s=x+2^j by linarith,
      show 2^j*(i+2*1)+s=x+2*2^j by linarith]
    exact he
  · apply h.local_bound k r
    intro L
    obtain ⟨x,hx,_,he⟩ := h' (max L (2^j*2^j))
    have := mul_self_nonneg ((2:ℤ)^j)
    exact ⟨x,2^j,by omega,by positivity,by omega,he⟩
  · apply h.local_bound k r
    intro L
    obtain ⟨_,x,d,_,hx,hd,_,hc,he⟩ := Flare.gale (zoom_inj hp _ _) ((global_tail h4).sub _ _) h'
      (fun _ => 0) (by simp [Cheap]) 0 (max 1 L)
    simp only [pow_zero,one_mul] at hc
    exact ⟨x,d,by omega,hd,by omega,he⟩

/-- No exclusion with summable logarithmic price can hold on the whole line. -/
theorem impossible (hp : Function.Injective p) (h4 : FourFree p) (hm : 10^26 ≤ M.scale) :
    ¬Deny p M := fun h =>
  no_budget hm (compass hp h4 (h.calm hp h4) (h.rev.calm (rev_inj hp) (reverse_free h4))) h

end Erdos195.Branch
