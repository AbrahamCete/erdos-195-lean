import Erdos195.Mantissa

/-!
# Small steps far from the origin

A span no longer than the local width meets at most two cells; across
the octave boundary the leading digits change from 31 to 16. Thus an
equal bit preference anywhere in the span forces an equal stamp.
-/

namespace Erdos195.Mantissa

theorem nine {u : ℕ} (h : 512 ≤ u) : 9 ≤ u.log2 := by
  by_contra! h'
  have := (Nat.log2_lt (by omega : u ≠ 0)).mp h'
  omega

private theorem close_heads {u v : ℕ} (hn : 7 ≤ u.log2) (hl : u ≤ v)
    (hr : v ≤ u+width u)
    (he : head u % 2 = head v % 2) : u.log2 = v.log2 ∧ head u = head v := by
  let w := width u
  have hp : 0 < w := by unfold w width; positivity
  have hu : 0 < u := by
    by_contra! h
    rw [show u = 0 by omega] at hn
    contradiction
  have h₁ : 2^u.log2 = 16*w := by
    change 2^u.log2 = 2^4 * 2^(u.log2-4)
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have h₂ : 2^(u.log2+1) = 32*w := by rw [pow_succ, h₁]; omega
  have ha := Nat.log2_self_le (show u ≠ 0 by omega)
  have hb := Nat.lt_log2_self (n := u)
  have h₃ : u/w < 32 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have h₄ : v/w < u/w+2 := by
    change v ≤ u+w at hr
    rw [Nat.div_lt_iff_lt_mul hp, add_mul]
    have := Nat.lt_mul_div_succ u hp
    rw [mul_add, mul_one, mul_comm w] at this
    omega
  by_cases hv : v < 32*w
  · have hn' : v.log2 = u.log2 := by
      rw [Nat.log2_eq_log_two (n := v)]
      exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
    have hw' : width v = w := by unfold w width; rw [hn']
    have hv' : head v = v/w := by rw [head, hw']
    rw [hv'] at he ⊢
    change u/w % 2 = v/w % 2 at he
    have := Nat.div_le_div_right (c := w) hl
    exact ⟨hn'.symm, show u/w = v/w by omega⟩
  have hn' : v.log2 = u.log2+1 := by
    rw [Nat.log2_eq_log_two (n := v)]
    apply Nat.log_eq_of_pow_le_of_lt_pow (by omega)
    change v ≤ u+w at hr
    rw [pow_succ, h₂]; omega
  have hw' : width v = w*2 := by
    unfold w width
    rw [hn', show u.log2+1-4 = (u.log2-4)+1 by omega, pow_succ]
  change v ≤ u+w at hr
  have hv' : head v = 16 := by
    rw [head, hw']
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hs : 32 ≤ v/w := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hu' : head u = 31 := show u/w = 31 by omega
  omega

private theorem far_bit {u s k : ℕ} (ht : k+7 ≤ u.log2) (hs : s ≤ 1) :
    fav (ticket u s) k = ↑((1+s+head u%2)%2) := by
  have hx : 2*(ticket u s / 2048) ≠ k+5 := by
    rw [ticket_tier hs, tier]
    omega
  rw [fav, ite_eq_right hx]
  unfold ticket cell
  omega

private theorem far_tie {x y : ℤ} {k T U : ℕ} (ht : T ≤ U)
    (hU : ∀ u : ℕ, U ≤ u → k+7 ≤ u.log2 ∧ T ≤ width u)
    (hx : U ≤ mag x) (hy : U ≤ mag y) (hd : x ≤ y ∧ y ≤ x+T)
    (he : fav (stamp x) k = fav (stamp y) k) : stamp x = stamp y := by
  obtain ⟨hlx, hwx⟩ := hU _ hx
  obtain ⟨hly, hwy⟩ := hU _ hy
  have hsign : signBit x = signBit y := by
    unfold mag at hx hy; unfold signBit
    split_ifs at * <;> omega
  unfold stamp at he ⊢
  rw [hsign] at he ⊢
  have hs : signBit y ≤ 1 := by unfold signBit; split <;> omega
  rw [far_bit hlx hs, far_bit hly hs] at he
  have hb : head (mag x) % 2 = head (mag y) % 2 := by omega
  have hv : mag x ≤ mag y + T ∧ mag y ≤ mag x + T := by
    unfold mag
    split_ifs <;> omega
  have hboth : (mag x).log2 = (mag y).log2 ∧ head (mag x) = head (mag y) := by
    rcases le_total (mag x) (mag y) with h | h
    · exact close_heads (by omega) h (by omega) hb
    · obtain ⟨h₁, h₂⟩ := close_heads (by omega) h (by omega) hb.symm
      exact ⟨h₁.symm, h₂.symm⟩
  unfold ticket tier cell
  rw [hboth.1, hboth.2]

private theorem no_skip {x y z : ℤ} {k : ℕ}
    (h : edge k x y = edge k y z) (hp : x / 2^k % 2 ≠ y / 2^k % 2) :
    stamp x ≠ stamp z := by
  intro he
  rcases lt_trichotomy (stamp x) (stamp y) with hxy | hxy | hxy
  · rw [edge_high hxy, edge_low (he ▸ hxy)] at h
    contradiction
  · rw [edge_tie hxy, edge_tie (hxy.symm.trans he), ← hxy, decide_eq_decide] at h
    have := fav_bit (stamp x) k
    omega
  · rw [edge_low hxy, edge_high (he ▸ hxy)] at h
    contradiction

private theorem no_loop {a b c d : ℤ} {k : ℕ}
    (h : edge k a b = edge k b c) (h' : edge k b c = edge k c d)
    (hne : stamp a ≠ stamp c) : stamp a ≠ stamp d := by
  intro he
  have high {x y : ℤ} (h : edge k x y = true) : stamp x ≤ stamp y := by
    by_contra! h'
    rw [edge_low h'] at h
    contradiction
  have low {x y : ℤ} (h : edge k x y = false) : stamp y ≤ stamp x := by
    by_contra! h'
    rw [edge_high h'] at h
    contradiction
  cases h₁ : edge k a b
  · have u := low h₁
    have v := low (h.symm.trans h₁)
    have w := low (h'.symm.trans (h.symm.trans h₁))
    omega
  · have u := high h₁
    have v := high (h.symm.trans h₁)
    have w := high (h'.symm.trans (h.symm.trans h₁))
    omega

theorem far_flex {a b c d : ℤ} {k T U : ℕ} (ht : T ≤ U)
    (hU : ∀ u : ℕ, U ≤ u → k+7 ≤ u.log2 ∧ T ≤ width u)
    (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) (hd : d ≤ a+T)
    (hf : (U:ℤ) ≤ a ∨ d < -(U:ℤ))
    (hp : a / 2^k % 2 ≠ b / 2^k % 2) (hp' : b / 2^k % 2 ≠ c / 2^k % 2) :
    bend k a b c d = true := by
  have hh (x : ℤ) (hx : a ≤ x ∧ x ≤ d) : U ≤ mag x := by
    unfold mag; split <;> omega
  have ha' := hh a (by omega)
  have hb' := hh b (by omega)
  have hc' := hh c (by omega)
  have hd' := hh d (by omega)
  simp only [bend, Bool.or_eq_true, bne_iff_ne]
  by_contra! h
  have h₁ := no_skip h.1 hp
  have h₂ := no_skip h.2 hp'
  have h₃ := no_loop h.1 h.2 h₁
  have h₄ := mt (far_tie ht hU ha' hc' (by omega)) h₁
  have h₅ := mt (far_tie ht hU hb' hd' (by omega)) h₂
  have h₆ := mt (far_tie ht hU ha' hd' (by omega)) h₃
  have pa := fav_bit (stamp a) k
  have pb := fav_bit (stamp b) k
  have pc := fav_bit (stamp c) k
  have pd := fav_bit (stamp d) k
  have ha'' := far_tie ht hU ha' hb' (by omega) (by omega)
  have hc'' := far_tie ht hU hc' hd' (by omega) (by omega)
  have he := h.1.trans h.2
  rw [edge_tie ha'', edge_tie hc'', decide_eq_decide] at he
  omega

theorem far {a b c d : ℤ} {k : ℕ} (hk : k < 2)
    (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) (hd : d ≤ a+18)
    (hf : 512 ≤ a ∨ d < -512)
    (hp : a / 2^k % 2 ≠ b / 2^k % 2) (hp' : b / 2^k % 2 ≠ c / 2^k % 2) :
    bend k a b c d = true := by
  have hU (u : ℕ) (hu : 512 ≤ u) : k+7 ≤ u.log2 ∧ 18 ≤ width u := by
    have := nine hu
    exact ⟨by omega, le_trans (by decide : 18 ≤ (2:ℕ)^5)
      (Nat.pow_le_pow_right (by decide) (by omega))⟩
  exact far_flex (by decide : 18 ≤ 512) hU ha hb hc hd hf hp hp'

end Erdos195.Mantissa
