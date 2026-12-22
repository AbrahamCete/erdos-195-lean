import Erdos195.SwellBend

/-! # A long crossing costs even at two short test strips -/

namespace Erdos195.Swell
open Erdos195.Span Flare Finset

variable {p : Ranking} {m i j l L t : ℤ} {n : ℕ} {a : ℝ} {f : ℤ → ℝ}

theorem Purse.length (w : Purse p m) (hL : 8 ≤ L)
    (h : ∀ a : ℤ, 0 ≤ a → a < 8 → t ≤ p a)
    (h' : ∀ a : ℤ, L-8 ≤ a → a < L → (p a:ℤ) < t) : 16*start*m < L := by
  by_contra! h₁
  obtain ⟨x,hx,hb,hr⟩ : ∃ x : ℤ, 0 ≤ x ∧ x ≤ 1 ∧ p x < p (x+1) := by
    rcases w.base.either (x := 0) (by decide) with hr|hr
    · exact ⟨0,le_rfl,by decide,hr⟩
    exact ⟨1,by decide,le_rfl,hr⟩
  let z := L-4+(x+1-L)%2
  have hz : L-4 ≤ z ∧ z ≤ L-3 ∧ (z-x)%2=1 := by unfold z;omega
  have hh := h _ hx (by omega)
  have := h' z (by omega) (by omega)
  have := h' (z+2) (by omega) (by omega)
  exact w.tooSoon (q := 1) (by decide) hr ⟨hx,by omega,by omega⟩ ⟨hx,by omega,by omega⟩
    (a := z) (b := z+2) ⟨z-x,hz.2.2,by omega⟩ ⟨z+2-x,by omega,by omega⟩
    (by omega) (by omega) (by omega) (by omega)

private theorem choose_cell {F : Bits} (hw : m=Q*l) (hl : 0 < l)
    (hn : ∀ r ∈ row Q, 0 ≤ f r) (hf : ∑ r ∈ row Q, f r ≤ Q*a) (ha : a ≤ 1/32)
    (hF : F ⊆ row Q) (hc : m ≤ 4*((wt F+2)*l)) :
    ∃ r ∈ F, f r ≤ 1/2 := by
  have hs : Q ≤ 4*(wt F+2) := le_of_mul_le_mul_right (by rw [mul_assoc,←hw];exact hc) hl
  have ht := sum_le_sum_of_subset_of_nonneg hF (fun r hr _ => hn r hr)
  by_contra! h
  have hh := sum_le_sum (s := F) (fun r hr => (h r hr).le)
  rw [sum_const,nsmul_eq_mul] at hh
  have hw' : (Q:ℝ) ≤ 4*((F.card:ℝ)+2) := by unfold wt at hs;exact_mod_cast hs
  have := hh.trans (ht.trans hf)
  norm_num [Q] at hw' this
  linarith

theorem Charge.cross (h : Charge (stamp p) m (factor^n) f) (hw : m=Q*l) (hl : 0 < l)
    (hn : ∀ r ∈ row Q, 0 ≤ f r) (hf : ∑ r ∈ row Q, f r ≤ Q*a) (ha : a ≤ 1/32)
    (hi : 0 ≤ i) (hj : i ≤ j) (h₁ : Regular (stamp p) m i) (h₂ : Regular (stamp p) m j)
    (ho : 8*wt (early (stamp p) m i t) ≤ 3*m)
    (he : 5*m ≤ 8*wt (early (stamp p) m j t)) : factor^n ≤ 4*((j:ℝ)-i) := by
  have hd : Mesh m Q := ⟨⟨40,by decide⟩,⟨l,hw⟩⟩
  obtain ⟨F,hF,hg,hh⟩ := cells hw hl (h₁.pure hd le_rfl t) (h₂.pure hd le_rfl t)
    (early_sub _ _ _ _)
  have hu := (wt_inc _ _).trans hh
  obtain ⟨r,hr,hb⟩ := choose_cell hw hl hn hf ha hF (by omega)
  have hs := h r (hF hr) i j t hi hj (hg r hr)
  have hk : 1/2 ≤ credit (f r) := le_trans (by linarith) (le_max_left _ _)
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hk 2)
    (pow_pos factor_pos n).le
  linarith

theorem Charge.passage (hc : Charge (stamp p) m (factor^n) f) (w : Purse p m)
    (hm : m = Q*l) (hl : 0 < l) (hn : ∀ r ∈ row Q, 0 ≤ f r)
    (hf : ∑ r ∈ row Q, f r ≤ Q*a) (ha : a ≤ 1/32) (hL : 8 ≤ L)
    (ho : ∀ a : ℤ, 0 ≤ a → a < 8 → t ≤ p a)
    (he : ∀ a : ℤ, L-8 ≤ a → a < L → (p a:ℤ) < t) :
    factor^n*m < 4*(L:ℝ) := by
  have hp := w.pos
  have hu := w.length hL ho he
  let k := L/m
  have low : k*m ≤ L := Int.ediv_mul_le L hp.ne'
  have high : L < k*m+m := by
    have := Int.lt_ediv_add_one_mul_self L hp
    rw [add_mul,one_mul] at this
    exact this
  have big : 2*rad+10 ≤ k := by
    apply le_of_mul_le_mul_right _ hp
    norm_num [rad,start] at hu ⊢
    omega
  obtain ⟨i,hi,hi',h₁⟩ := w.sweep.clear 1 (by decide)
  obtain ⟨j,hj,hj',h₂⟩ := w.sweep.clear (k-2-rad) (by unfold rad at *;omega)
  have h₃ := mul_le_mul_of_nonneg_right hi hp.le
  have h₄ := mul_le_mul_of_nonneg_right hi' hp.le
  have h₅ := mul_le_mul_of_nonneg_right hj hp.le
  have h₆ := mul_le_mul_of_nonneg_right (show j ≤ k-2 by omega) hp.le
  rw [sub_mul,sub_mul] at h₅
  rw [sub_mul] at h₆
  have hb : 8 ≤ m := (show (8:ℤ) ≤ 8*Q by decide).trans w.big
  have hij : i ≤ j := by omega
  have A := w.front (i := i) hm hl ho (by omega) (by norm_num [start,rad] at h₄ ⊢;omega)
  have B := w.rear (i := j) hm hl he (mul_nonneg (by omega) hp.le) (by omega)
    (by norm_num [start,rad] at h₅ ⊢;omega)
  have hs := hc.cross hm hl hn hf ha (by omega) hij h₁ h₂ A B
  have hd := mul_le_mul_of_nonneg_right hs (by exact_mod_cast hp.le : (0:ℝ) ≤ m)
  have ht : ((j:ℝ)-i)*m < L := by exact_mod_cast (show (j-i)*m < L by rw [sub_mul];omega)
  linarith

theorem Pool.passage (h : Pool (n+1) p m a) (ha : a ≤ 1/32) (hL : 8 ≤ L)
    (ho : ∀ a : ℤ, 0 ≤ a → a < 8 → t ≤ p a)
    (he : ∀ a : ℤ, L-8 ≤ a → a < L → (p a:ℤ) < t) :
    factor^n*m < 4*(L:ℝ) := by
  have h₀ : a < 1 := by linarith
  obtain ⟨l,f,hm,hl,hn,hf,hc⟩ := h.paid h₀
  have w := h.purse h₀
  exact hc.passage w hm hl hn hf ha hL ho he

end Erdos195.Swell
