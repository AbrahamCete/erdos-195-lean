import Erdos195.Corridor

/-!
# Quadratic transport through directional windows

On going from one row of 2^k points to the next, at most *one*
column can cease to follow a fixed time. Every comparison between
two distinct columns persists if only the later endpoint advances.
Thus all but one of the columns may act as successive relays.
-/

namespace Erdos195.Direction.Corridor

variable {R : RelationZ} {O H a q x y t : ℤ} {n : ℕ}

private theorem persist (w : Corridor R O H) (ha : O ≤ a) (hq : 0 < q)
    (hb : q ≤ H) {i m : ℤ} (hi : -H ≤ q*i) (hi' : q*i ≤ H)
    (hm : 0 < m) (hm' : q*m ≤ H) (hp : i%2 = 1) (he : m%2 = 0)
    (hr : R a (a+q*i)) : R a (a+q*i+q*m) := by
  obtain ⟨j,A,hj,hj',hn,h⟩ := w.plate ha hq hb
  have ht := mul_pos hq hm
  have he' : (i+m)%2 = 1 := by omega
  rw [add_assoc,← mul_add]
  by_cases hz : j = 0
  · have hs := h 0 i (by simp; omega) (by simp; omega) (by omega)
      (by omega) (by omega) (by omega)
    have hu := h 0 (i+m) (by simp; omega) (by simp; omega)
      (by rw [mul_add]; omega) (by rw [mul_add]; omega) (by omega) (by omega)
    simp only [mul_zero,add_zero] at hs hu
    exact hu.mpr (hs.mp hr)
  · have hs := h i 0 (by omega) (by omega) (by simp; omega) (by simp; omega)
      (by omega) (by omega)
    have hu := h (i+m) 0 (by rw [mul_add]; omega) (by rw [mul_add]; omega)
      (by simp; omega) (by simp; omega) (by omega) (by omega)
    simp only [mul_zero,add_zero] at hs hu
    have hne : a ≠ a+q*(i+m) := by
      intro hx
      have hh := mul_eq_zero.mp (show q*(i+m) = 0 by omega)
      omega
    exact (w.total hne).resolve_right (fun hr' =>
      w.asymm hr (hs.mpr (hn _ _ (by omega) (hu.mp hr'))))

theorem advance (w : Corridor R O H) (ha : O ≤ a) (hq : 0 < q)
    (hb : q*2^n ≤ H) {i j : ℤ} (hi : 0 ≤ i) (hi' : i < 2^n)
    (hj : 0 ≤ j) (hj' : j < 2^n)
    (hr : R (a+q*i) (a+q*j)) : R (a+q*i) (a+q*j+q*2^n) := by
  have hn : i ≠ j := by rintro rfl; exact w.asymm hr hr
  obtain ⟨k,r,b,c,_,_,hp,h₁,h₂⟩ := first_split i j hn
  have he : 2^k*(c-b) = j-i := by rw [h₁,h₂]; ring
  have hk : k < n := by
    by_contra! h
    have hh := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) h
    rcases lt_or_gt_of_ne (show b ≠ c by omega) with ht|ht
    · have := le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℤ)^k)
        (show 1 ≤ c-b by omega)
      omega
    · have := le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℤ)^k)
        (show 1 ≤ b-c by omega)
      rw [show (2:ℤ)^k*(b-c) = -(2^k*(c-b)) by ring] at this
      omega
  have hk' := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hk.le
  have hq' := mul_le_mul_of_nonneg_left hk' hq.le
  have h₃ := mul_nonneg hq.le hi
  have h₄ := mul_nonneg hq.le hj
  have h₅ := mul_lt_mul_of_pos_left hi' hq
  have h₆ := mul_lt_mul_of_pos_left hj' hq
  have e₁ : q*2^k*(c-b) = q*j-q*i := by rw [mul_assoc,he,mul_sub]
  have e₂ : q*2^k*2^(n-k) = q*2^n := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le hk.le]
  have e₃ : (2:ℤ)^(n-k)%2 = 0 := by
    rw [show n-k = (n-k-1)+1 by omega,pow_succ,Int.mul_emod_left]
  have h' := w.persist (show O ≤ a+q*i by omega)
    (show 0 < q*2^k by positivity) (by omega) (i := c-b)
    (by omega) (by omega) (by positivity : 0 < (2:ℤ)^(n-k))
    (by omega) (by omega) e₃
  rw [e₁,e₂,show a+q*i+(q*j-q*i) = a+q*j by omega] at h'
  exact h' hr

private theorem drop {P : ℕ → Prop} (h : P 0) {m : ℕ} (hm : ¬P m) :
    ∃ k : Fin m, P k.val ∧ ¬P (k.val+1) := by
  classical
  induction m with
  | zero => exact (hm h).elim
  | succ m ih =>
    by_cases h' : P m
    · exact ⟨⟨m,by omega⟩,h',hm⟩
    obtain ⟨i,hi⟩ := ih h'
    exact ⟨⟨i.val,by omega⟩,hi⟩

/-- At least one survivor after fewer rows than columns. -/
theorem conveyor (w : Corridor R O H) (ha : O ≤ a) (hq : 0 < q) (hb : q*2^n ≤ H)
    {m : ℕ} (hm : m < 2^n)
    (hs : ∀ i : Fin (2^n), R t (a+q*i.val)) :
    ∃ i : Fin (2^n), R t (a+(m:ℤ)*(q*2^n)+q*i.val) := by
  classical
  by_contra! hn
  let z (s : ℕ) := a+(s:ℤ)*(q*2^n)
  have he (i : Fin (2^n)) : ∃ k : Fin m,
      R t (z k.val+q*i.val) ∧ ¬ R t (z (k.val+1)+q*i.val) :=
    drop (P := fun s => R t (z s+q*i.val)) (by simpa [z] using (hs i)) (hn i)
  choose f hf using he
  have bad (i j : Fin (2^n)) (h : f i = f j) :
      ¬ R (z (f i).val+q*i.val) (z (f i).val+q*j.val) := by
    intro hr
    have hz : O ≤ z (f i).val := by unfold z; exact ha.trans (le_add_of_nonneg_right (by positivity))
    have ih : (i.val:ℤ) < 2^n := by exact_mod_cast i.isLt
    have jh : (j.val:ℤ) < 2^n := by exact_mod_cast j.isLt
    have hh := w.trans (hf i).1 (w.advance hz hq hb (by positivity) ih (by positivity) jh hr)
    rw [h,show z (f j).val+q*j.val+q*2^n = z ((f j).val+1)+q*j.val by
      unfold z; push_cast; ring] at hh
    exact (hf j).2 hh
  have hinj : Function.Injective f := by
    intro i j h
    by_contra ne
    have ne' : z (f i).val+q*i.val ≠ z (f i).val+q*j.val := by
      intro e
      exact ne (Fin.ext (by exact_mod_cast mul_left_cancel₀ hq.ne' (add_left_cancel e)))
    have hh := (w.total ne').resolve_left (bad i j h)
    rw [h] at hh
    exact bad j i h.symm hh
  have := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at this
  omega

/-- Use a common residue at both ends; a strip of width proportional
to 2^n bridges a gap of length 4^n. -/
theorem fast_link (w : Corridor R O H) (ho : O ≤ x) (hq : 0 < q)
    (hb : q*2^n ≤ H) (hl : x+4*H < y) (hd : y-x ≤ 2^n*2^n)
    (r : ℤ) (hs : ∀ z, x < z → z ≤ x+2*H → q ∣ z-r → R x z)
    (ht : ∀ z, y-2*H ≤ z → z < y → q ∣ z-r → R z y) : R x y := by
  let D := q*2^n
  have hp : 0 < D := by unfold D; positivity
  have hh : D ≤ H := hb
  have hq' := le_mul_of_one_le_right hq.le
    (one_le_pow₀ (by decide : (1:ℤ) ≤ 2) (n := n))
  let a := x+1+(r-(x+1))%q
  have ha : x < a ∧ a ≤ x+q := by
    have := Int.emod_nonneg (r-(x+1)) hq.ne'
    have := Int.emod_lt_of_pos (r-(x+1)) hq
    unfold a; omega
  have he (i : ℤ) : q ∣ a+q*i-r := by
    refine ⟨i-(r-(x+1))/q,?_⟩
    have := Int.emod_add_mul_ediv (r-(x+1)) q
    rw [mul_sub]; unfold a; omega
  let m := ((y-D-a)/D).toNat
  have hm : (m:ℤ) = (y-D-a)/D := Int.toNat_of_nonneg
    (Int.ediv_nonneg (by omega) hp.le)
  have hn : m < 2^n := by
    have hv := le_mul_of_one_le_left (show 0 ≤ (2:ℤ)^n by positivity) (show 1 ≤ q by omega)
    have hu := mul_le_mul_of_nonneg_left hv (show 0 ≤ (2:ℤ)^n by positivity)
    have hg : (m:ℤ) < 2^n := by
      rw [hm,Int.ediv_lt_iff_lt_mul hp]
      unfold D; omega
    exact_mod_cast hg
  have fit (i : Fin (2^n)) : 0 ≤ q*i.val ∧ q*i.val < D :=
    ⟨by positivity, mul_lt_mul_of_pos_left (by exact_mod_cast i.isLt) hq⟩
  have hs' (i : Fin (2^n)) : R x (a+q*i.val) := by
    have := fit i
    exact hs _ (by omega) (by omega) (he _)
  obtain ⟨i,hi⟩ := w.conveyor (show O ≤ a by omega) hq hb hn hs'
  have hu : (m:ℤ)*D ≤ y-D-a := by rw [hm]; exact Int.ediv_mul_le _ hp.ne'
  have hd' : y-D-a < ((m:ℤ)+1)*D :=
    (Int.ediv_lt_iff_lt_mul hp).mp (by omega)
  rw [add_mul,one_mul] at hd'
  have := fit i
  change R x (a+(m:ℤ)*D+q*i.val) at hi
  refine w.trans hi (ht _ (by omega) (by omega) ?_)
  rw [show a+(m:ℤ)*D+q*i.val = a+q*((m:ℤ)*2^n+i.val) by unfold D; ring]
  exact he _

end Erdos195.Direction.Corridor
