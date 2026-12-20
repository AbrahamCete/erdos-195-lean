import Erdos195.StripFork

/-! # The first dyadic depth with no large class -/

open Finset

namespace Erdos195.Strip

private theorem resolves {Y : Finset ℤ} (hy : Y.Nonempty) (W : Finset ℤ) :
    ∃ k : ℕ, ∀ r : ℤ, #(Y ∩ piece W (2^k) r) ≤ 1 := by
  obtain ⟨x,_,hx⟩ := exists_max_image Y Int.natAbs hy
  let k := 2*x.natAbs
  refine ⟨k,fun r => card_le_one.mpr ?_⟩
  intro u hu v hv
  obtain ⟨hu1,hu2⟩ := mem_inter.mp hu
  obtain ⟨hv1,hv2⟩ := mem_inter.mp hv
  have hd := dvd_sub (mem_piece.mp hu2).2 (mem_piece.mp hv2).2
  rw [show u-r-(v-r) = u-v by omega] at hd
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_pow,show (2:ℤ).natAbs = 2 by decide]
  have := Nat.lt_pow_self (n := k) (a := 2) (by decide)
  have := hx _ hu1
  have := hx _ hv1
  unfold k at *
  omega

theorem Fork.size {W U V : Finset ℤ} (h : Fork W U V) (Y : Finset ℤ) :
    #(Y ∩ U)+#(Y ∩ V) = #(Y ∩ (U ∪ V)) := by
  have hd : Disjoint (Y ∩ U) (Y ∩ V) := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact disjoint_left.mp h.sep (mem_inter.mp hx).2 (mem_inter.mp hx').2
  rw [inter_union_distrib_left,card_union_of_disjoint hd]

/-- At the first depth with every child below the threshold,
some parent is still above it. -/
theorem split {W Y : Finset ℤ} {n : ℕ} (hsub : Y ⊆ W) (hn : 0 < n) (hy : n < #Y) :
    ∃ U V : Finset ℤ, Fork W U V ∧ #(Y ∩ V) ≤ #(Y ∩ U) ∧
      #(Y ∩ U) ≤ n ∧ n < #(Y ∩ U)+#(Y ∩ V) := by
  classical
  obtain ⟨K,hK⟩ := resolves (card_pos.mp (hn.trans hy)) W
  have h : ∃ k : ℕ, ∀ r : ℤ, #(Y ∩ piece W (2^k) r) ≤ n :=
    ⟨K,fun r => (hK r).trans hn⟩
  have hl := Nat.find_spec h
  cases hk : Nat.find h with
  | zero =>
    have he : piece W 1 0 = W := by
      ext x
      simp only [mem_piece,one_dvd,and_true]
    have := hl 0
    rw [hk,pow_zero,he,inter_eq_left.mpr hsub] at this
    omega
  | succ k =>
    have h' := Nat.find_min h (m := k) (by omega)
    push Not at h'
    obtain ⟨r,hr⟩ := h'
    rw [hk,pow_succ'] at hl
    have hh := binary W (show 0 < (2:ℤ)^k by positivity) r
    have hs := hh.size Y
    rw [branches] at hs
    rcases le_total #(Y ∩ piece W (2*2^k) (r+2^k)) #(Y ∩ piece W (2*2^k) r)
      with ha|ha
    · exact ⟨_,_,hh,ha,hl r,by omega⟩
    · exact ⟨_,_,hh.swap,ha,hl (r+2^k),by omega⟩

end Erdos195.Strip
