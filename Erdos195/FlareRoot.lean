import Erdos195.FlarePair

/-! # A recurrent line forces inward triples of square-root width -/

namespace Erdos195.Flare
open Beacon Surge Tide

/-- Exact square-root scale. The positive constant is chosen once. -/
def Root (p : Ranking) : Prop :=
  ∃ C : ℤ, 0 < C ∧ ∀ L : ℤ, ∃ x d : ℤ, L ≤ x ∧ 0 < d ∧ d*d ≤ C*x ∧ Desc p x d

variable {p : Ranking} {k : ℕ} {r : ℤ}

theorem Root.lift (h : Root (zoom p k r)) : Root p := by
  obtain ⟨C,hC,h⟩ := h
  let d : ℤ := 2^k
  have hd : 1 ≤ d := one_le_pow₀ (by decide)
  refine ⟨2*d*C, by positivity, fun L => ?_⟩
  obtain ⟨x,g,hx,hg,hcost,hf⟩ := h (max 1 (max (L-r) (-2*r)))
  have he := le_mul_of_one_le_left (show 0 ≤ x by omega) hd
  refine ⟨d*x+r,d*g,by omega,by positivity,?_,?_⟩
  · have := mul_le_mul_of_nonneg_left hcost (mul_self_nonneg d)
    have := mul_le_mul_of_nonneg_left (show d*x ≤ 2*(d*x+r) by omega)
      (by positivity : 0 ≤ d*C)
    linarith
  · change p (d*(x+2*g)+r) < p (d*(x+g)+r) ∧ p (d*(x+g)+r) < p (d*x+r) at hf
    rwa [show d*(x+2*g)+r = d*x+r+2*(d*g) by ring, show d*(x+g)+r=d*x+r+d*g by ring] at hf

/-- One-sided statement: recurrent increasing unit triples alone suffice. -/
theorem recurrent_bound (hp : Function.Injective p) (h4 : TailFree p)
    (h : ∀ L : ℤ, ∃ x ≥ L, Asc p x 1) :
    ∀ L : ℤ, ∃ x d : ℤ, L ≤ x ∧ 0 < d ∧ d*d ≤ 4*10^18*x ∧ Desc p x d := by
  obtain ⟨T,ht,hf⟩ := guards h4
  let S := Finset.Icc T (T+102)
  obtain ⟨B,hB⟩ := prior hp (S.sup p + 1)
  intro L
  obtain ⟨x,hx,hr⟩ := h (max (2*T+400) (max (8*10^18) (max (B+56) (2*L))))
  have he (a : ℤ) (ha : T ≤ a) (ha' : a ≤ T+102) (u : ℤ) (hu : x-56 ≤ u) (_ : u ≤ x+7) :
      p a < p u := by
    have hh : p a ≤ S.sup p := Finset.le_sup (f := p) (show a ∈ S from
      Finset.mem_Icc.mpr ⟨ha,ha'⟩)
    have := hB u (by omega)
    omega
  have hc : 4*toll 1 (x+108) ≤ x*x := by
    have := mul_le_mul_of_nonneg_right (show 8*10^18 ≤ x by omega) (by omega : 0 ≤ x)
    unfold toll;omega
  obtain ⟨z,t,hz,hs,hh,hd⟩ := single hp ht hf (by omega) hc he hr
  unfold toll at hh
  exact ⟨z,t,by omega,hs,by omega,hd⟩

theorem recurrent (hp : Function.Injective p) (h4 : TailFree p)
    (h : ∀ L : ℤ, ∃ x ≥ L, Asc p x 1) : Root p :=
  ⟨4*10^18,by decide,recurrent_bound hp h4 h⟩

theorem persistent (hp : Function.Injective p) (h4 : TailFree p)
    (h : Persistent p) : Root p := by
  obtain ⟨j,s,h|h⟩ := h
  · apply Root.lift (k := j) (r := s)
    apply recurrent (zoom_inj hp _ _) (h4.sub _ _)
    intro L
    obtain ⟨x,hx,hr,he⟩ := h (2^j*L+s)
    have hh := Int.emod_add_mul_ediv x (2^j)
    rw [hr] at hh
    let i := x/2^j
    have hd : (0:ℤ) < 2^j := by positivity
    have ht : 2^j*i+s=x := by unfold i;omega
    refine ⟨i,Int.le_of_mul_le_mul_left (by omega) hd,?_⟩
    unfold Asc zoom
    rw [ht,show 2^j*(i+1)+s=x+2^j by linarith,show 2^j*(i+2*1)+s=x+2*2^j by linarith]
    exact he
  · refine ⟨1,by decide,fun L => ?_⟩
    obtain ⟨x,hx,_,he⟩ := h (max L (2^j*2^j))
    exact ⟨x,2^j,by omega,by positivity,by omega,he⟩

end Erdos195.Flare
