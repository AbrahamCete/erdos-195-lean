import Erdos195.SurfBank
import Erdos195.SurfHalo

/-! # Dense coverage with a finite alphabet of signed odd factors -/

namespace Erdos195.Surf
open Shoal Beacon Swell Tide Finset

def keys (C : ℤ) := (Icc (-C) C).filter (fun z => z%2 = 1)

variable {b h L i j : ℕ} {E : ℝ} {p : Ranking} {Z : Stop} {x y z C : ℤ}

theorem mem_keys : z ∈ keys C ↔ |z| ≤ C ∧ z%2 = 1 := by
  simp only [keys,mem_filter,mem_Icc,abs_le]

private theorem gear_le (hi : i ≤ h) (j : ℕ) :
    gear (j+i) ≤ 2^(2*h)*gear j := by
  unfold gear
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold notch;omega

theorem odd_core (hz : z ≠ 0) (hb : |z| ≤ 2^h)
    (w : core p gear z (L*2^(2*h)+1) j x) :
    ∃ (y : ℤ) (i : ℕ), y ∈ keys (2^h) ∧ i ≤ h ∧ core p gear y L (j+i) x := by
  have hh : Inward.ThinStep |z| z := ⟨0,z,le_rfl,by simp⟩
  obtain ⟨y,hy,ho,i,he⟩ := hh.odd hz
  have hi : i ≤ h := by
    apply (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp
    rw [he,abs_mul,abs_of_pos (by positivity : 0 < (2:ℤ)^i)] at hb
    exact (le_mul_of_one_le_right (by positivity) (show 0 < |y| from abs_pos.mpr (by omega))).trans hb
  refine ⟨y,i,mem_keys.mpr ⟨hy.trans hb,ho⟩,hi,?_⟩
  obtain ⟨hx,hL,hd⟩ := w
  have eq : y*2^(j+i)=z*2^j := by rw [he,pow_add];ring
  have ht : x*z=x*y*2^i := by rw [he];ring
  unfold core;rw [eq]
  rw [ht] at hx
  refine ⟨pos_of_mul_pos_left hx (by positivity),le_trans ?_ hL,hd⟩
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact_mod_cast (show L*gear (j+i) ≤ (L*2^(2*h)+1)*gear j by
    refine le_trans (Nat.mul_le_mul_left _ (gear_le hi j)) ?_
    rw [←mul_assoc];gcongr;omega)

theorem Bureau.density (v : Bureau b h E) (hp : Function.Injective p) (h4 : FourFree p)
    (w : ∀ z ∈ keys (2^(h+100)), ∀ j x, core p gear z L j x → Z.mark j x) :
    1 ≤ 2^(h+100)*Z.size := by
  let M := L*2^(2*(h+100))+1
  have ha (x z : ℤ) (j : ℕ) (hz : z ≠ 0) (hb : |z| ≤ 2^(h+100))
      (ww : core p gear z M j x) : (Z.halo (2^(h+100))).mark j x := by
    obtain ⟨y,i,hy,hi,hh⟩ := odd_core hz hb ww
    exact Stop.soon (w y hy _ _ hh) hi
  refine le_trans ?_ (Z.maximal (by positivity : (0:ℝ) ≤ 2^(h+100)))
  apply le_of_eq
  symm
  apply v.full (L := M) hp h4
  · intro x z i hz hu hx hd
    have hv := gentle.1 i
    have hm : 0 < M := by unfold M;omega
    have ht : 0 < x := lt_of_lt_of_le (mul_pos (mul_pos (Int.natCast_pos.mpr hm)
      (Int.natCast_pos.mpr hv)) (mul_pos hz (by positivity))) hx
    refine ha x z i hz.ne' (by rwa [abs_of_pos hz]) ⟨mul_pos ht hz,?_,hd⟩
    rwa [abs_of_pos (by positivity : 0 < z*2^i),abs_of_pos ht]
  intro x z i hz hu hx hd
  have hv := gentle.1 i
  have hm : 0 < M := by unfold M;omega
  have ht : 0 < x := lt_of_lt_of_le (mul_pos (mul_pos (Int.natCast_pos.mpr hm)
      (Int.natCast_pos.mpr hv)) (mul_pos hz (by positivity))) hx
  rw [Stop.flip_mark]
  refine ha (-x) (-z) i (by omega) (by rwa [abs_neg,abs_of_pos hz]) ⟨by
    rw [neg_mul_neg];exact mul_pos ht hz,?_,?_⟩
  · rwa [neg_mul,abs_neg,abs_neg,abs_of_pos (by positivity : 0 < z*2^i),abs_of_pos ht]
  simpa only [Desc,rev,neg_add,mul_neg,neg_mul] using hd

end Erdos195.Surf
