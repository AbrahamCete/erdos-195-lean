import Erdos195.BeaconHarvest

/-!
# Three monotone triples on one and the same arithmetic line

The step and its residue are common to all three witnesses. The sign
of monotonicity need not be common; the starts differ by at least two
steps, so the triples are edge-disjoint.
-/

namespace Erdos195.Beacon
open Chord

variable {p : Ranking} {x y r d : ℤ} {K : ℕ}

theorem line_inj (hp : Function.Injective p) (hd : d ≠ 0) (r : ℤ) :
    Function.Injective (line p r d) := by
  intro i j he
  exact mul_left_cancel₀ hd (add_right_cancel (hp (show p (d*i+r)=p (d*j+r) from he)))

theorem line_free (h : FourFree p) (r d : ℤ) : FourFree (line p r d) := by
  intro i j he
  have hh := h (d*i+r) (d*j+r) he
  rw [show 2*(d*j+r)-(d*i+r)=d*(2*j-i)+r by ring,
    show 3*(d*j+r)-2*(d*i+r)=d*(3*j-2*i)+r by ring] at hh
  exact hh

def Triple (p : Ranking) (x d : ℤ) :=
  (p x < p (x+d) ∧ p (x+d) < p (x+2*d)) ∨
  (p (x+2*d) < p (x+d) ∧ p (x+d) < p x)

theorem triple (hp : Function.Injective p) (hd : 0 < d) {i : ℤ}
    (h : Turn (line p r d) 1 i) : Triple p (d*i+r) d := by
  unfold Turn Fast line at h
  rw [show d*(i+1)+r=d*i+r+d by ring,show d*(i+1+1)+r=d*i+r+2*d by ring] at h
  have := hp.ne (by omega : d*i+r ≠ d*i+r+d)
  have := hp.ne (by omega : d*i+r+d ≠ d*i+r+2*d)
  unfold Triple
  omega

theorem gap (hp : Function.Injective p) (h : FourFree p) (he : x < y)
    (hx : Turn p 1 x) (hy : Turn p 1 y) : x+1 < y := by
  by_contra ht
  rw [show y=x+1 by omega] at hy
  unfold Turn Fast at hx hy
  by_cases f : p x < p (x+1)
  · have hh := h x (x+1) f
    rw [show 2*(x+1)-x=x+1+1 by omega,show 3*(x+1)-2*x=x+1+1+1 by omega] at hh
    exact hh (hx.mp f) (hy.mp (hx.mp f))
  · have := hp.ne (by omega : x ≠ x+1)
    have := hp.ne (by omega : x+1 ≠ x+1+1)
    have := hp.ne (by omega : x+1+1 ≠ x+1+1+1)
    have hh := h (x+1+1+1) (x+1+1) (by omega)
    rw [show 2*(x+1+1)-(x+1+1+1)=x+1 by omega,
      show 3*(x+1+1)-2*(x+1+1+1)=x by omega] at hh
    exact hh (by omega) (by omega)

theorem trio (hp : Function.Injective p) (h : FourFree p) :
    ∃ r d, 0 < d ∧ Trio (line p r d) := by
  by_contra! hbad
  have u : Budget p 2 := ⟨hp,h,fun k r => Few.two (hbad r (2^k) (by positivity))⟩
  obtain ⟨x,d,hd,hs,_⟩ := u.outlier (V := 1) (R := 4) le_rfl le_rfl
  exact hbad x d hd hs.trio

theorem three (hp : Function.Injective p) (h : FourFree p) :
    ∃ r d i j k : ℤ, 0 < d ∧ i+1 < j ∧ j+1 < k ∧
      Triple p (d*i+r) d ∧ Triple p (d*j+r) d ∧ Triple p (d*k+r) d := by
  obtain ⟨r,d,hd,i,j,k,h₁,h₂,hi,hj,hk⟩ := trio hp h
  have hf := line_free h r d
  have he := line_inj hp hd.ne' r
  exact ⟨r,d,i,j,k,hd,gap he hf h₁ hi hj,gap he hf h₂ hj hk,
    triple hp hd hi,triple hp hd hj,triple hp hd hk⟩

/-- Either arbitrarily many monotone triples on a *dyadic* line, or
a rigid one-turn tail in every fixed node, with aberrant triples on
sufficiently deep nodes at every radial ratio. -/
theorem dichotomy (hp : Function.Injective p) (h : FourFree p) :
    (∀ K : ℕ, ∃ (k : ℕ) (r : ℤ), ¬Few K (zoom p k r)) ∨
    (∃ K : ℕ, Budget p K ∧ ∀ (k : ℕ) (r : ℤ),
      (∃ B : ℤ, 1 ≤ B ∧ ∀ d : ℤ, B ≤ d → d%2=1 → ∀ u : ℤ,
        ∃! i, Turn (line (zoom p k r) u d) 1 i) ∧
      ∀ V R : ℤ, 1 ≤ V → 4 ≤ R → Outlier (zoom p k r) V R) := by
  by_cases he : ∃ K : ℕ, Budget p K
  · obtain ⟨K,b⟩ := he
    exact .inr ⟨K,b,fun k r => ⟨(b.sub k r).single,fun _ _ => (b.sub k r).outlier⟩⟩
  · left
    intro K
    by_contra! hh
    exact he ⟨K,hp,h,hh⟩

end Erdos195.Beacon
