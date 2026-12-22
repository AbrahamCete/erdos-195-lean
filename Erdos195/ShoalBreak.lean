import Erdos195.ShoalBank
import Erdos195.ShoalReserve

/-! # No summable list covers all inward starts on both sides -/

namespace Erdos195.Shoal
open Beacon Branch

variable {J Q R b h L : ℕ} {u F Γ : ℕ → ℕ} {M : Budget}
  {p : Ranking} {B : Tags} {E : ℝ}

theorem Cash.solvent (hs : Cash J h L F Γ M E) (hw : Monotone Γ) (he : 0 ≤ E)
    (hp : Function.Injective p) (h4 : FourFree p) (hB : posted p J h L F B)
    (ht : Summable (loadAt Γ B)) : Solvent p M (tax Γ B E) := by
  refine ⟨hp,h4,fun k r => mul_nonneg (by positivity) (reserve_nonneg _ _ _ _ _),
    tax_split ht he,?_⟩
  intro k r x hc
  exact hs p B hp h4 hB k r x (tax_small ht he hw hc)

/-- Finite exceptions are allowed, as are infinitely many exceptions
at a given stride in the same column. A failure at a small mass of
nodes is paid for in the returning tree; it is not ruled out a priori. -/
theorem Cash.breakdown (hs : Cash J h L F Γ M E) (hw : Monotone Γ)
    (hm : 10^26 ≤ M.scale) (hl : 1 < E)
    (hp : Function.Injective p) (h4 : FourFree p)
    (east : posted p J h L F B) (west : posted (rev p) J h L F (transpose B)) :
    ¬Summable (loadAt Γ B) := by
  intro ht
  have he : 0 ≤ E := by linarith
  have a := hs.solvent hw he hp h4 east ht
  have ht' : Summable (loadAt Γ (transpose B)) := by rwa [load_transpose]
  have z := hs.solvent hw he (rev_inj hp) (Surge.reverse_free h4) west ht'
  rw [tax_transpose] at z
  obtain ⟨k,r,hc⟩ := tax_light ht he
  have hz : Solvent (rev (rev p)) M (reverse (reverse (tax Γ B E))) := by
    rwa [show rev (rev p)=p by funext x;simp [rev],
      show reverse (reverse (tax Γ B E)) = tax Γ B E by funext k r;simp [reverse]]
  exact Grid.impossible (show Grid M k from ⟨p,r,hm,_,a.small.grant z.small,z.small.grant hz.small⟩) a.bound z.bound hc

theorem Mint.breakdown (v : Mint J Q R b h u F Γ)
    (hp : Function.Injective p) (h4 : FourFree p)
    (east : posted p J h L F B) (west : posted (rev p) J h L F (transpose B)) :
    ¬Summable (loadAt Γ B) := by
  obtain ⟨M,E,hm,hl,hs⟩ := v.cash L
  exact hs.breakdown v.road.weight hm hl hp h4 east west

end Erdos195.Shoal
