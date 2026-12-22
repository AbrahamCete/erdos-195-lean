import Erdos195.SurfTicket
import Erdos195.SurfDensity

/-! # Issuing tickets on all live cylinders -/

namespace Erdos195.Surf
open Shoal Branch Tide Beacon Swell

/-- All sufficiently short inward turns with bounded residual factor
are stopped. For now the residual factor need not be odd. -/
def Listens (p : Ranking) (Z : Stop) (h L : ℕ) :=
  ∀ (a z : ℤ) (i : ℕ), 0 < z → z ≤ 2^h → (L:ℤ)*gear i*(z*2^i) ≤ a →
    Desc p a (z*2^i) → Z.mark i a

noncomputable def feeAt (Z : Stop) (E : ℝ) : Weight :=
  fun k r => 8*(32*E*fan)*(Z.part k r).size/2^k

variable {b h L n u k : ℕ} {E : ℝ} {p : Ranking} {Z : Stop} {r x : ℤ}

private theorem file (hB : Listens p Z h L) (hu : minimum b h L k ≤ u)
    (hx : 2^(Swell.size*u) ≤ 2^k*x+r) :
    Veil (zoom p k r) (Z.part k r) (x-100) (bits b (batch*(u+1)+1)) h := by
  intro a z i ha hz hb hi hd
  refine hB _ z (k+i) hz hb (Swell.cover hu hx ha hz hb hi) ?_
  unfold Desc zoom at hd
  unfold Desc;rw [pow_add]
  ring_nf at hd ⊢
  exact hd

theorem Bureau.solvent (v : Bureau b h E) (hp : Function.Injective p)
    (h4 : FourFree p) (hB : Listens p Z (h+100) L) :
    Solvent p (meter b (h+100) L) (feeAt Z E) := by
  have he : 0 ≤ E := by linarith [v.price]
  refine ⟨hp,h4,?_,?_,?_⟩
  · intro k r
    have := (Z.part k r).size_nonneg
    unfold feeAt;positivity
  · intro k r j
    unfold feeAt
    rw [←add_div,←mul_add,Z.split_pair,pow_succ]
    exact le_of_eq (by field_simp)
  intro k r x hs hx
  unfold feeAt at hs
  rw [div_mul_cancel₀ _ (by positivity)] at hs
  obtain ⟨u,hu,hl,hg⟩ := afford hx
  let X := 2^k*x+r
  have hc : 6*X ≤ 2^k*↑(6*X.toNat:ℕ) := by
    refine le_trans ?_ (le_mul_of_one_le_left (Int.natCast_nonneg _) (one_le_pow₀ (by decide)))
    omega
  exact ⟨_,hc,v.ticket (zoom_inj hp _ _) (Surge.affine_free h4 _ _) (by linarith)
    (file hB hu hl) (range_width b u hg)⟩

/-- The same returning-tree contradiction is available *at each root*
with sufficiently small conditional mass, not just at level zero. -/
theorem Bureau.full (v : Bureau b h E) (hp : Function.Injective p) (h4 : FourFree p)
    (east : Listens p Z (h+100) L)
    (west : Listens (rev p) Z.flip (h+100) L) : Z.size = 1 := by
  let M := meter b (h+100) L
  have a := v.solvent hp h4 east
  have z := v.solvent (rev_inj hp) (Surge.reverse_free h4) west
  rw [show feeAt Z.flip E = reverse (feeAt Z E) by
    funext k r;unfold feeAt reverse;rw [Stop.flipped]] at z
  have hz : Solvent (rev (rev p)) M (reverse (reverse (feeAt Z E))) := by
    rw [show rev (rev p)=p by funext x;simp [rev],
      show reverse (reverse (feeAt Z E)) = feeAt Z E by funext k r;simp [reverse]]
    exact a
  apply Stop.full (j := 0) (C := 2^28*(8*(32*E*fan)))
  intro k _ r _
  refine le_of_not_gt fun hc => Grid.impossible
    (show Grid M k from ⟨p,r,le_rfl,_,a.small.grant z.small,z.small.grant hz.small⟩) a.bound z.bound ?_
  change feeAt Z E k r * 2^(k+28) ≤ 1
  rw [feeAt,pow_add,←mul_assoc,div_mul_cancel₀ _ (by positivity)]
  linarith

end Erdos195.Surf
