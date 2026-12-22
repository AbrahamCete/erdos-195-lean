import Erdos195.RivetBits
import Erdos195.RichCell

/-!
# Forcing a rich cell on the fast half

No hypothesis on the particular clock is needed. Use the same
successive-height exclusion as for rich cells, but *inside* the
preferred first bit. This leaves the other half available for
independently choosing the two ends of the returning demand.
-/

namespace Erdos195.Rivet
open Thin Ray

variable (p : Plan) (i : ℕ)

theorem fast_cell :
    ∃ (k : ℕ) (a b : ℤ), Split k a b ∧ p.H i a = p.H i b ∧
      k < p.H i a ∧ Fast (p.e i) a := by
  by_contra! h
  have skip (m : ℕ) :
      ∃ r : ℤ, 0 ≤ r ∧ r < 2^(m+1) ∧ ∀ x : ℤ, Fast (p.e i) (2^(m+1)*x+r) ∧
        m+1 < p.H i (2^(m+1)*x+r) := by
    induction m with
    | zero =>
      have := bit_cases (p.e i) 0 0
      refine ⟨bit (p.e i) 0 0,by omega,by norm_num; omega,?_⟩
      intro x
      refine ⟨by unfold Fast; norm_num; omega,?_⟩
      exact lt_of_le_of_lt (by have := p.depth i; omega) (p.bounds _ _).1
    | succ m ih =>
      obtain ⟨r,hr,hr',ha⟩ := ih
      rw [pow_succ _ (m+1)]
      by_cases good : ∀ x : ℤ, m+2 < p.H i (2^(m+1)*(2*x)+r)
      · exact ⟨r,hr,by omega,fun x => by
          rw [mul_assoc]; exact ⟨(ha _).1,good x⟩⟩
      push Not at good
      obtain ⟨x,hx⟩ := good
      refine ⟨2^(m+1)+r,by omega,by omega,?_⟩
      intro y
      rw [show (2:ℤ)^(m+1)*2*y+(2^(m+1)+r) = 2^(m+1)*(2*y+1)+r by ring]
      have hs : Split (m+1) (2^(m+1)*(2*x)+r) (2^(m+1)*(2*y+1)+r) :=
        ⟨r,_,_,hr,hr',by omega,rfl,rfl⟩
      obtain ⟨f,l⟩ := ha (2*x)
      obtain ⟨g,t⟩ := ha (2*y+1)
      refine ⟨g,lt_of_not_ge ?_⟩
      intro v
      exact h (m+1) _ _ hs (by omega) l f
  obtain ⟨r,_,_,hh⟩ := skip (p.clock i).cost
  exact (hh 0).2.not_ge ((p.bounds _ _).2.trans (Nat.le_succ _))

/-- The projections can be varied independently. All points stay in
the preferred parity, which is not an output of the unpinned grid. -/
theorem fast_grid :
    ∃ A B P : ℤ, 0 < P ∧ ∀ u v : ℕ, u ≤ i → v ≤ i →
      let X := A + (u:ℤ)*P
      let Y := B + (v:ℤ)*P
      Pair p i X Y ∧ Fast (p.e i) X ∧ Fast (p.e i) Y ∧ 4*(p.K i:ℤ) < Y := by
  obtain ⟨k,x,y,s,he,hk,f⟩ := fast_cell p i
  obtain ⟨A,B,h⟩ := p.rectangle s he rfl hk.le
  have fast {a : ℤ} (ha : p.H i a = p.H i x) : Fast (p.e i) a := by
    by_contra hg
    have := p.tied_depth (wins_zero f hg).1 ha.symm
    have := p.depth i
    omega
  have big : 4*(p.K i:ℤ) < 2^(p.H i x) := by
    have hK : 2*(p.K i:ℤ) < 2^(p.K i) := by exact_mod_cast modulus_large (p.depth i)
    have hh := (p.bounds i x).1
    have hq := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hh
    rw [pow_succ] at hq
    omega
  refine ⟨A,B,2*2^k,by positivity,?_⟩
  intro u v hu hv
  obtain ⟨q,g,z⟩ := h u v hu hv
  exact ⟨q,fast z,fast (q.tie.symm.trans z),by omega⟩

end Erdos195.Rivet
