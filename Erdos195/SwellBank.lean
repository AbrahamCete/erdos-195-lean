import Erdos195.SwellMeter

/-! # The sub-square-root comparison budget cannot be paid on both rays -/

namespace Erdos195.Swell
open Shoal Branch Tide Beacon

variable {Γ : ℕ → ℕ} {b h L n u k : ℕ} {E : ℝ} {p : Ranking} {B : Tags}
    {r x : ℤ}

private theorem file (hB : posted p 0 h L gear B) (hu : minimum b h L k ≤ u)
    (hx : 2^(size*u) ≤ 2^k*x+r) :
    Filed (zoom p k r) (shade B k r) (x-100) (bits b (batch*(u+1)+1)) h := by
  intro a z i ha hz hb hi hd
  have he : Desc p (2^k*a+r) (z*2^(k+i)) := by
    unfold Desc zoom at hd
    unfold Desc;rw [pow_add]
    ring_nf at hd ⊢
    exact hd
  obtain ⟨_,hg,hg'⟩ := hB _ _ _ hz hb
    (by rw [Nat.zero_add,Nat.div_one];exact cover hu hx ha hz hb hi) he
  exact in_shade hg hg'

private theorem enough (he : 1 < E) : 1 < 256*E*(fan:ℝ) := by
  norm_num [fan];linarith

theorem Office.cash (v : Office Γ b h E) (L : ℕ) :
    Cash 0 (h+100) L gear Γ (meter b (h+100) L) (256*E*fan) := by
  intro p B hp h4 hB k r x hs hx
  obtain ⟨u,hu,hl,hg⟩ := afford hx
  let X := 2^k*x+r
  have hc : 6*X ≤ 2^k*↑(6*X.toNat:ℕ) := by
    refine le_trans ?_ (le_mul_of_one_le_left (Int.natCast_nonneg _) (one_le_pow₀ (by decide)))
    omega
  have he := hs.clear v.first (enough v.price)
  exact ⟨_,hc,v.ticket (zoom_inj hp _ _) (Surge.affine_free h4 _ _) hs he
    (file hB hu hl) (range_width b u hg)⟩

theorem Office.breakdown (v : Office Γ b h E)
    (hp : Function.Injective p) (h4 : FourFree p)
    (east : posted p 0 (h+100) L gear B)
    (west : posted (rev p) 0 (h+100) L gear (transpose B)) :
    ¬Summable (loadAt Γ B) :=
  (v.cash L).breakdown v.weight le_rfl (enough v.price) hp h4 east west

end Erdos195.Swell
