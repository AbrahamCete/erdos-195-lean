import Erdos195.SpanSprint

/-! # A strict power saving on the linear bound for transport -/

namespace Erdos195.Span
open Finset

theorem dyadic {V : ℤ} (h : 0 < V) : ∃ k : ℕ, V ≤ (2:ℤ)^k ∧ (2:ℤ)^k ≤ 2*V := by
  have he : ∃ n : ℕ, V ≤ (2:ℤ)^n := by
    refine ⟨V.toNat,?_⟩
    have hu : (V.toNat:ℤ) < 2^V.toNat := by exact_mod_cast Nat.lt_two_pow_self
    rw [Int.toNat_of_nonneg h.le] at hu
    exact hu.le
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find he) with h₀|h₀
  · rw [h₀,pow_zero]; omega
  · have hi := Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega)
    rw [show Nat.find he = Nat.find he - 1 + 1 by omega,pow_succ]
    omega

private theorem scale {m V : ℤ} (hm : Dy m) (hv : 0 < V) (hh : R*V < m) :
    ∃ d e S : ℤ, Mesh m d ∧ Dy e ∧ m = d*e ∧ e = 4096*S ∧ 1048576*V ≤ S ∧ 2*e ≤ R*V := by
  obtain ⟨l,rfl⟩ := hm
  obtain ⟨k,hl,hu⟩ := dyadic hv
  have hc : 2*(2:ℤ)^(36+k) ≤ R*V := by
    rw [pow_add]
    change 2*(68719476736*(2:ℤ)^k) ≤ R*V
    unfold R; omega
  have hk : 36+k ≤ l := by
    apply (pow_le_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp
    have : 0 < (2:ℤ)^(36+k) := by positivity
    omega
  have hm : (2:ℤ)^l = 2^(l-(36+k))*2^(36+k) := by rw [← pow_add,Nat.sub_add_cancel hk]
  refine ⟨2^(l-(36+k)),2^(36+k),16777216*2^k,⟨⟨_,rfl⟩,⟨_,hm⟩⟩,⟨_,rfl⟩,hm,?_,by omega,hc⟩
  rw [pow_add]
  change 68719476736*(2:ℤ)^k = 4096*(16777216*2^k)
  omega

variable {p : Clock} {m n L V : ℤ}

theorem Bound.improve (w : Board p m n) (hv : 0 < V) (hl : V ≤ L)
    (g : Bound p m n L V) : Bound p m n (Q*L) (R*V) := by
  intro a b t ha hab hb hlen
  by_contra! h
  have he := g.slope (hv.trans_le hl) hv
  have hm : R*V < m := h.trans_le ((wt_mono (sdiff_subset.trans
    (early_sub _ _ _ _))).trans (wt_row w.pos.le).le)
  obtain ⟨d,e,S,hd,hw,hc,hs,hS,hf⟩ := scale w.width hv hm
  have h₀ : a+1 < b-1 := by
    by_contra! h'
    have h₁ := he a b t ha hab hb
    have h₂ := mul_lt_mul_of_pos_right h (hv.trans_le hl)
    have h₃ := mul_le_mul_of_nonneg_right (show b-a ≤ 2 by omega) hv.le
    have h₄ := le_mul_of_one_le_right hv.le (show 1 ≤ L by omega)
    rw [mul_assoc] at h₂
    unfold R at h₂
    omega
  obtain ⟨r,hr,hr',he₁,he₂⟩ := w.reserve hd hw hc ha hb (by omega) t (hf.trans_lt h)
  obtain ⟨i,j,hi,hij,hj,hg,h₁,h₂⟩ :=
    w.trunk hd hw hc (by omega) (by omega) h₀.le he₁ he₂
  have hfit := he.fit (hv.trans_le hl) hv ha hlen hb (by omega) hij.le (by omega) h hg
  have v : View m n e (j-i) d r i :=
    ⟨hd.dy,hw,hc,hr,hr',by omega,by omega,by omega⟩
  obtain ⟨hx,hy⟩ := v.ends h₁ (by rwa [show i+(j-i) = j by omega])
  exact Race.impossible ⟨v.board w,he.view v (hv.trans_le hl),hv,hl,hs,hS,hx,hy,hfit⟩

/-- In any dyadic row of any size, offered Q^k transitions, at most
(Q-1)^k lanes can move from late to early, for every time cut. -/
theorem Board.transport (w : Board p m n) (k : ℕ) : Bound p m n (Q^k) (R^k) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    intro i j t hi hj hn h
    rcases (show j = i ∨ j = i+1 by omega) with rfl|rfl
    · simp [gain]
    · exact w.one hi (by omega) t
  | succ k ih =>
    rw [pow_succ',pow_succ']
    exact Bound.improve w (pow_pos (by decide) _) (pow_le_pow_left₀ (by decide) (by decide) _) ih

end Erdos195.Span
