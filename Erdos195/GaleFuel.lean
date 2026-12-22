import Erdos195.GaleFault

/-! # Quadratic logarithmic fuel for every descent -/

namespace Erdos195.Gale
open Erdos195.Span Finset

abbrev Coin := ℤ × ℕ × ℕ × ℤ

def purse (k : ℕ) : Finset Coin :=
  Icc 1 20 ×ˢ range (k+6) ×ˢ range (k+2) ×ˢ Icc (-4) 4

def face (z : Coin) := 2*(2:ℤ)^z.2.1 + z.2.2.2*2^z.2.2.1

def ledger (k : ℕ) (d : ℤ) := (purse k).filter fun z => face z ≤ 2*z.1*d

def quota (k : ℕ) := 180*(k+6)*(k+2)

variable {k i j : ℕ} {d v c : ℤ}

theorem ledger.bound (k : ℕ) (d : ℤ) : (ledger k d).card ≤ quota k := by
  apply (card_filter_le ..).trans
  simp only [purse,quota,card_product,Int.card_Icc,card_range]
  norm_num
  exact le_of_eq (by ring)

theorem ledger.grow (k : ℕ) (h : v ≤ d) : ledger k v ⊆ ledger k d := by
  intro z hz
  obtain ⟨hu,hh⟩ := mem_filter.mp hz
  have hc := (mem_Icc.mp (mem_product.mp hu).1).1
  exact mem_filter.mpr ⟨hu,hh.trans (mul_le_mul_of_nonneg_left h (by omega))⟩

private theorem slot (hv : v < d) (hc : 1 ≤ c)
    (hi : |c*d-2^i| ≤ 2*(d-v))
    (hl : d-v ≤ 2^j) (hu : 2^j ≤ 2*(d-v)) :
    ∃ b : ℤ, -4 ≤ b ∧ b ≤ 4 ∧
      2*c*v < 2*2^i+b*2^j ∧ 2*2^i+b*2^j ≤ 2*c*d := by
  have hj : (0:ℤ) < 2^j := by positivity
  let a := 2*c*d-2*2^i
  let b := a/2^j
  have ha := abs_le.mp hi
  have hx : -4*2^j ≤ a ∧ a ≤ 4*2^j := by unfold a;rw [mul_assoc];omega
  have mm := Int.ediv_mul_add_emod a ((2:ℤ)^j)
  have me := Int.emod_nonneg a (ne_of_gt hj)
  have hg := Int.emod_lt_of_pos a hj
  have lo : -4 ≤ b := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right (show b+1 ≤ -4 by omega) hj.le
    rw [add_mul,one_mul] at this
    unfold b at this
    omega
  have hh : 2*(d-v) ≤ 2*c*d-2*c*v := by
    have := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hv.le)
    linarith
  refine ⟨b,lo,Int.ediv_le_of_le_mul hj hx.2,?_⟩
  unfold b a at *
  omega

theorem Debit.pay (h : Debit d v) (hd : d ≤ 2^k) :
    (ledger k v).card < (ledger k d).card := by
  obtain ⟨c,i,hc,hc',hi,hi'⟩ := h.mark
  obtain ⟨j,hj,hj'⟩ := dyadic (sub_pos.mpr h.drop)
  obtain ⟨b,hb,hb',up,lo⟩ := slot h.drop hc hi' hj hj'
  have ei : i ≤ k+5 := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℤ))).mp
    rw [pow_add,show (2:ℤ)^5=32 by decide]
    have := h.pos;have := h.drop;omega
  have ej : j ≤ k+1 := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℤ))).mp
    rw [pow_succ]
    have := h.pos;omega
  have hm : (c,i,j,b) ∈ purse k := mem_product.mpr ⟨mem_Icc.mpr ⟨hc,hc'⟩,
    mem_product.mpr ⟨mem_range.mpr (show i<k+6 by omega),mem_product.mpr ⟨mem_range.mpr
      (show j<k+2 by omega),mem_Icc.mpr ⟨hb,hb'⟩⟩⟩⟩
  apply card_lt_card
  apply (ssubset_iff_of_subset (ledger.grow k h.drop.le)).mpr
  exact ⟨(c,i,j,b),mem_filter.mpr ⟨hm,lo⟩,fun h => not_lt_of_ge (mem_filter.mp h).2 up⟩

end Erdos195.Gale
