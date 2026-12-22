import Erdos195.SurfFocus
import Erdos195.SurfPair

/-! # One signed odd factor accounts for nearly every path after zooming -/

namespace Erdos195.Surf
open Erdos195.Span Shoal Filter Swell

variable {p : Ranking} {r d z a C : ℤ} {L N J k : ℕ}

theorem zoom_trace (p : Ranking) (r d z a : ℤ) (L N J k : ℕ) :
    (trace (swath p r d z L N) (k+J)).part k a =
    trace (swath p (r+d*a) (d*2^k) z L N) J := by
  apply Stop.ext
  intro n x
  have he (j : ℕ) (y : ℤ) : swath p r d z L N (k+j) (2^k*y+a) ↔
      swath p (r+d*a) (d*2^k) z L N j y := by
    unfold swath
    dsimp only
    rw [show r+d*(2^k*y+a)=(r+d*a)+d*2^k*y by ring,
      show d*(z*2^(k+j))=d*2^k*(z*2^j) by rw [pow_add];ring]
  constructor
  · rintro ⟨i,hi,hu,u,h₀,g,hg⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
    rw [pow_add] at hg
    refine ⟨j,by omega,by omega,x+2^j*g,?_,g,by ring⟩
    rw [←he,show 2^k*(x+2^j*g)+a=u by linarith]
    exact h₀
  rintro ⟨j,hj,hu,y,hy,g,hg⟩
  refine ⟨k+j,by omega,by omega,2^k*y+a,(he j y).mpr hy,g,?_⟩
  rw [add_sub_add_right_eq_sub,←mul_sub,hg,pow_add,mul_assoc]

/-- The factor, unlike the cylinder, is independent of ε. -/
theorem Full.shore (w : Full p C) (r d : ℤ) (hd : 0 < d) :
    ∃ z ∈ keys C, Strong (swath p r d z) ∧
      ∀ ε : ℝ, 0 < ε → ∀ I : ℕ, ∃ k ≥ I, ∃ a ∈ row (2^k),
        ∀ L N J, 1-ε < (trace (swath p (r+d*a) (d*2^k) z L N) J).size := by
  obtain ⟨z,hz,hh⟩ := w.factor r d hd
  refine ⟨z,hz,hh.strong,?_⟩
  intro ε he I
  obtain ⟨k,hk,a,ha,ht⟩ := hh.focus (staged_swath _ _ _) he I
  exact ⟨k,hk,a,ha,fun L N J => by rw [←zoom_trace];exact ht L N (k+J)⟩

/-- All conclusions refer to the relative coordinate in the
indicated lattice. They count residues, not multiplicities. -/
theorem common : ∃ C : ℤ, 0 < C ∧ ∀ p : Ranking, Function.Injective p →
    FourFree p → ∀ r d : ℤ, 0 < d →
    ∃ z ∈ keys C, carries C (swath p r d z) ∧ Strong (swath p r d z) ∧
      ∀ L N h M J : ℕ, ∃ j ≥ J,
        M*2^j < price h j*(sites (swath p r d z L N) j).card := by
  obtain ⟨C,hC,v⟩ := surf
  refine ⟨C,hC,?_⟩
  intro p hp h4 r d hd
  obtain ⟨z,hz,hh⟩ := (v p hp h4).factor r d hd
  exact ⟨z,hz,hh,hh.strong,hh.strong.many⟩

end Erdos195.Surf
