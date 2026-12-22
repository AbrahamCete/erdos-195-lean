import Erdos195.GaleDebit

/-! # The nearest two marks on the even line -/

namespace Erdos195.Gale
open Erdos195.Span Finset

variable {p : Ranking} {T : ℕ} {l r m d : ℤ}

private theorem bracket (w : Field p T 0 (20*d)) (hd : 1 < d) (ho : d%2=1)
    (h : Return p T 0 d m) :
    ∃ s e : ℤ, 0 ≤ s ∧ s < d ∧ d < e ∧ e ≤ m*d ∧ s%2=0 ∧ e%2=0 ∧
      Dy (e-s) ∧ paint p T s = paint p T 0 ∧ paint p T e = paint p T 0 := by
  classical
  have hh : 2 ≤ m := h.1
  have hg : Gap (sub p 0 d) T 0 m := h.2.2.2
  have hi : m*d ≤ 20*d := mul_le_mul_of_nonneg_right h.2.1 (by omega)
  have he : paint p T 0 = paint p T (m*d) := by
    simpa only [paint.sub,zero_mul,zero_add] using hg.ends
  have op : (m*d)%2=0 := by rw [Int.mul_emod,h.2.2.1];simp
  have ge : 2*d ≤ m*d := mul_le_mul_of_nonneg_right hh (by omega)
  let f (z : ℤ) := paint p T (2*z) = paint p T 0
  let L := (Icc 0 (d/2)).filter f
  let R := (Icc (d/2+1) (m*d/2)).filter f
  have hl : L.Nonempty := ⟨0,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,by simp [f]⟩⟩
  have hr : R.Nonempty := ⟨m*d/2,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,
    by unfold f;rw [show 2*(m*d/2)=m*d by omega];exact he.symm⟩⟩
  let a := L.max' hl
  let b := R.min' hr
  obtain ⟨ha,u⟩ := mem_filter.mp (show a ∈ L from max'_mem L hl)
  obtain ⟨hb,v⟩ := mem_filter.mp (show b ∈ R from min'_mem R hr)
  obtain ⟨ha₀,ha₁⟩ := mem_Icc.mp ha
  obtain ⟨hb₀,hb₁⟩ := mem_Icc.mp hb
  unfold f at u v
  have hw : Dy (b-a) := by
    apply w.beam (x := 0) (by decide : (2:ℤ) ≠ 0) (by unfold Inside;omega)
      (by unfold Inside;omega) (by omega)
    · rw [zero_add,zero_add,mul_comm a,mul_comm b,u,v]
    · intro i i₀ i₁
      rw [zero_add,zero_add,mul_comm a,mul_comm i,u]
      intro e
      by_cases t : i ≤ d/2
      · exact not_lt_of_ge (le_max' L i (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,t⟩,e.symm⟩)) i₀
      · exact not_lt_of_ge (min'_le R i
          (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,e.symm⟩)) i₁
  obtain ⟨k,hk⟩ := hw
  exact ⟨2*a,2*b,by omega,by omega,by omega,by omega,by omega,by omega,
    ⟨k+1,by rw [pow_succ];omega⟩,u,v⟩

/-- Two exceptions of opposite parities enclose a shorter pair of
exceptions, retaining the very same stripe. -/
theorem Field.tighter (w : Field p T 0 (20*d)) (hd : 1 < d) (ho : d%2=1)
    (h : Return p T 0 d m) :
    ∃ a b : ℤ, Inside 0 (20*d) a ∧ Inside 0 (20*d) b ∧ a%2 ≠ b%2 ∧
      stripe p T a = stripe p T 0 ∧ stripe p T b = stripe p T 0 ∧ Debit d |b-a| := by
  obtain ⟨s,e,hs,hs',he,hu,os,oe,dy,es,ee⟩ := bracket w hd ho h
  obtain ⟨i,hi,hl,oi,v⟩ := shrink hd ho h.2.2.1 h.2.1 hs hs' he hu oe dy
  have big := mul_le_mul_of_nonneg_right h.2.1 (show 0 ≤ d by omega)
  have low := mul_pos hi (show 0 < d by omega)
  have high := mul_lt_mul_of_pos_right hl (show 0 < d by omega)
  have op : (i*d)%2=1 := by rw [Int.mul_emod,oi,ho];decide
  have other (z : ℤ) (hz : 0 < z) (hu' : z < m) (odd : (z*d)%2=1) :
      stripe p T (z*d) = stripe p T 0 := by
    apply (stripe_eq (by omega)).mpr
    simpa only [paint.sub,zero_mul,zero_add,ne_eq,eq_comm] using h.2.2.2.middle z hz hu'
  rcases le_total (d-s) |e-i*d| with g|g
  · have ht := other 1 (by decide) (by have := h.1;omega) (by omega)
    rw [one_mul] at ht
    rw [min_eq_left g] at v
    exact ⟨s,d,by unfold Inside;omega,by unfold Inside;omega,by omega,
      by unfold stripe;omega,ht,by rwa [abs_of_pos (by omega)]⟩
  · rw [min_eq_right g] at v
    exact ⟨i*d,e,by unfold Inside;omega,by unfold Inside;omega,by omega,
      other i hi hl op,by unfold stripe;omega,v⟩

end Erdos195.Gale
