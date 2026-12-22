import Erdos195.CovePair

/-! # A nearby pair in the returning color, without a logarithmic charge -/

namespace Erdos195.Cove
open Erdos195.Gale Finset

variable {p : Ranking} {T : ℕ} {l r m d : ℤ}

private theorem skew (h : d%2=1) (hm : 2 ≤ m) (hu : m ≤ 20) : ¬(32:ℤ) ∣ m*d := by
  intro e
  have hd : Nat.Coprime 2 d.natAbs :=
    Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have g : (2:ℕ)^5 ∣ m.natAbs*d.natAbs := by
    rw [←Int.natAbs_mul]
    exact Int.natAbs_dvd_natAbs.mpr e
  have := (hd.pow_left 5).dvd_of_dvd_mul_right g
  norm_num at this
  omega

/-- Look just at even positions of the initial color. At the first
failure of alignment modulo 32 the preceding gap must be at most 16. -/
theorem close_pair (w : Field p T l r) (hl : l ≤ 0) (hr : m*d ≤ r)
    (hd : 0 < d) (ho : d%2=1) (u : Return p T 0 d m) :
    ∃ a b : ℤ, 0 ≤ a ∧ a < b ∧ b ≤ m*d ∧ b-a ≤ 16 ∧ a%2=0 ∧ b%2=0 ∧
      paint p T a = paint p T 0 ∧ paint p T b = paint p T 0 := by
  classical
  have hm := u.1
  have hp := mul_pos (show 0 < m by omega) hd
  have ha : (m*d)%2=0 := by rw [Int.mul_emod,u.2.2.1];simp
  have hf : paint p T 0 = paint p T (m*d) := by
    simpa only [paint.sub,zero_mul,zero_add] using u.2.2.2.ends
  let L := (Icc 0 (m*d/2)).filter fun i => paint p T (2*i) = paint p T 0
  let S := L.filter fun i => ¬(16:ℤ) ∣ i
  have ne : S.Nonempty := by
    refine ⟨m*d/2,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,
      by rw [show 2*(m*d/2)=m*d by omega];exact hf.symm⟩,?_⟩⟩
    have := skew ho hm u.2.1
    omega
  let b := S.min' ne
  obtain ⟨hb,g⟩ := mem_filter.mp (show b ∈ S from min'_mem S ne)
  obtain ⟨hb',e⟩ := mem_filter.mp hb
  obtain ⟨b₀,b₁⟩ := mem_Icc.mp hb'
  let R := L.filter fun i => i < b
  have nr : R.Nonempty := ⟨0,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,by simp⟩,by omega⟩⟩
  let a := R.max' nr
  obtain ⟨ha',ab⟩ := mem_filter.mp (show a ∈ R from max'_mem R nr)
  obtain ⟨a₀,f⟩ := mem_filter.mp ha'
  have a₁ := (mem_Icc.mp a₀).1
  have da : (16:ℤ) ∣ a := by
    by_contra h
    exact (not_lt_of_ge (min'_le S a (mem_filter.mpr ⟨ha',h⟩))) ab
  obtain ⟨k,hk⟩ := w.beam (x := 0) (by decide : (2:ℤ) ≠ 0)
    (by unfold Inside;omega) (by unfold Inside;omega) ab
    (by rw [zero_add,zero_add,mul_comm a,mul_comm b,e,f])
    (by
      intro i hi hj
      rw [zero_add,zero_add,mul_comm a,mul_comm i,f]
      intro h
      exact (not_lt_of_ge (le_max' R i (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h.symm⟩,hj⟩))) hi)
  have kt : k ≤ 3 := by
    by_contra! h
    have q : (16:ℤ) ∣ b-a := by rw [hk];exact pow_dvd_pow (2:ℤ) (by omega : 4 ≤ k)
    omega
  have up : b-a ≤ 8 := by rw [hk];exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) kt
  exact ⟨2*a,2*b,by omega,by omega,by omega,by omega,by omega,by omega,f,e⟩

end Erdos195.Cove
