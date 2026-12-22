import Erdos195.SwellGate

/-! # Repeated arbitrary deletions in the strong transport argument

The surviving fraction at the leaves can tend to zero. At each node we
pay for the missing children from the fresh gain, not accumulated tax.
-/

namespace Erdos195.Jetty
open Erdos195.Span Swell Flare Outward Finset

def Grove : ℕ → Ranking → ℤ → Prop
  | 0, p, m => Purse p m
  | n+1, p, m => Purse p m ∧ Dy m ∧
      ∃ (l : ℤ) (F : Bits), m = Q*l ∧ 0 < l ∧ wt F ≤ 2048 ∧
        ∀ r ∈ row Q, r ∉ F → ∀ i : ℤ, 0 ≤ i → Grove n (lane p (i*m+r) Q) l

noncomputable def toll : ℝ := 2048/Q

noncomputable def fee (F : Bits) (i : ℤ) : ℝ := if i ∈ F then 1 else 0

variable {p : Ranking} {m l i j r t : ℤ} {n L D T : ℕ} {F : Bits}

theorem outlay : factor ≤ surplus*credit toll^2 := by
  norm_num [factor,surplus,credit,toll,Q,max_def]

theorem low : toll ≤ 1/32 := by norm_num [toll,Q]

theorem budget (hF : wt F ≤ 2048) : ∑ r ∈ row Q, fee F r ≤ Q*toll := by
  have hh : ((row Q).filter (· ∈ F)).card ≤ F.card :=
    card_le_card fun i hi => (mem_filter.mp hi).2
  have : ((row Q).filter (· ∈ F)).card ≤ 2048 := hh.trans (by unfold wt at hF;omega)
  rw [show (Q:ℝ)*toll = 2048 by norm_num [toll,Q]]
  unfold fee
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast this

private theorem payment (hm : m = Q*l)
    (hc : ∀ r ∈ row Q, r ∉ F → ∀ i : ℤ, 0 ≤ i → ∀ (j t : ℤ), 0 ≤ j →
      Off (stamp (lane p (i*m+r) Q)) l 0 t →
      On (stamp (lane p (i*m+r) Q)) l j t → factor^n ≤ j) :
    Charge (stamp p) m (factor^n) (fee F) := by
  intro r hr b e v hb he hs
  by_cases h : r ∈ F
  · have hh : (b:ℝ) ≤ e := by exact_mod_cast he
    simpa [fee,credit,h] using sub_nonneg.mpr hh
  obtain ⟨ho,he'⟩ := Swap.pass (p := p) hs hr hm
  have hh := hc r hr h b hb _ _ (sub_nonneg.mpr he) ho he'
  simpa [fee,credit,h] using hh

theorem Grove.cost (h : Grove n p m) (hi : 0 ≤ i)
    (ho : Off (stamp p) m 0 t) (he : On (stamp p) m i t) :
    factor^n ≤ i := by
  induction n generalizing p m i t with
  | zero =>
    rw [Grove] at h
    rw [pow_zero]
    exact_mod_cast (show (1:ℤ) ≤ start by decide).trans (h.slow hi ho he)
  | succ n ih =>
    rw [Grove] at h
    obtain ⟨u,hw,l,F,hm,hl,hf,hc⟩ := h
    have hs := payment (p := p) (F := F) (n := n) hm fun r hr hx b hb _ _ hj =>
      ih (hc r hr hx b hb) hj
    have hh := hs.bonus (pow_pos factor_pos _) (show toll < 1 by linarith [low])
      (budget hf) u.sweep (u.arch hw hi) hm hl (u.slow hi ho he) ho he
    rw [pow_succ']
    refine (mul_le_mul_of_nonneg_right outlay (pow_pos factor_pos _).le).trans ?_
    rwa [mul_right_comm,mul_assoc]

theorem Grove.passage (h : Grove (n+1) p m) {d : ℤ} (hL : 8 ≤ d)
    (ho : ∀ a : ℤ, 0 ≤ a → a < 8 → t ≤ p a)
    (he : ∀ a : ℤ, d-8 ≤ a → a < d → (p a:ℤ) < t) :
    factor^n*m < 4*(d:ℝ) := by
  rw [Grove] at h
  obtain ⟨u,_,l,F,hm,hl,hf,hc⟩ := h
  have hs := payment (p := p) (F := F) (n := n) hm fun r hr hx b hb _ _ hj =>
    (hc r hr hx b hb).cost hj
  exact hs.passage u hm hl (by intro r _;unfold fee;split <;> norm_num)
    (budget hf) low hL ho he

theorem Grove.transport (w : Grove (n+1) p m) (hd : 4*(D:ℝ) ≤ factor^n*m)
    (hL : 8 ≤ L) (hu : L ≤ D) (ho : mass p T 0 8 = 0)
    (he : mass p T (L-8) 8 = 8) : False := by
  obtain ⟨hl,hh⟩ := extremes hL ho he
  have hv := w.passage (d := L) (by omega) hl hh
  rw [Int.cast_natCast] at hv
  have : (L:ℝ) ≤ D := by exact_mod_cast hu
  linarith

end Erdos195.Jetty
