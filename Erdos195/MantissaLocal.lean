import Erdos195.MantissaOrder

/-! # Localization for every signed step, even the non-excluded ones -/

namespace Erdos195.Mantissa

private theorem factor (h : ℤ) (hp : 0 < h) : ∃ q k, q%2 = 1 ∧ 0 < q ∧ h = step q k := by
  by_cases ho : h%2 = 1
  · exact ⟨h, 0, ho, hp, by simp [step]⟩
  obtain ⟨q, k, hq, hp', he⟩ := factor (h/2) (by omega)
  refine ⟨q, k+1, hq, hp', ?_⟩
  rw [step, pow_succ, ← mul_assoc, ← step, ← he]
  omega
termination_by h.toNat

private theorem local_width {q : ℤ} {k : ℕ} (hq : 0 < q) (u : ℕ)
    (hu : 128*(step q k).toNat ≤ u) :
    k+7 ≤ u.log2 ∧ 3*(step q k).toNat ≤ width u := by
  have hp : (2:ℕ)^k ≤ (step q k).toNat := by
    have hh : (2:ℤ)^k ≤ step q k :=
      le_mul_of_one_le_left (by positivity) hq
    have hn : (((2:ℕ)^k):ℤ) ≤ step q k := by simpa using hh
    omega
  have hl : 2^(k+7) ≤ u := by rw [pow_add]; omega
  have hk : k+7 ≤ u.log2 := by
    by_contra! h
    exact not_lt.mpr hl ((Nat.log2_lt (ne_of_gt (lt_of_lt_of_le (by positivity) hl))).mp h)
  have he : 2^(u.log2+1) = 32 * width u := by
    change 2^(u.log2+1) = 2^5 * 2^(u.log2-4)
    rw [← pow_add, show 5+(u.log2-4) = u.log2+1 by omega]
  have hs := Nat.lt_log2_self (n := u)
  exact ⟨hk, by omega⟩

theorem localized {h : ℤ} (hp : 0 < h) (a b c d : ℤ)
    (hb : b = a + h) (hc : c = b + h) (hd : d = c + h)
    (hr : 128*h ≤ a ∨ d < -(128*h)) :
    ¬(orderKey a < orderKey b ∧ orderKey b < orderKey c ∧ orderKey c < orderKey d) ∧
    ¬(orderKey d < orderKey c ∧ orderKey c < orderKey b ∧ orderKey b < orderKey a) := by
  obtain ⟨q, k, ho, hq, rfl⟩ := factor h hp
  have hv : step q (k+6) = 64*step q k := by unfold step; rw [pow_add]; ring
  apply ap_of_bend ho k _ _ _ _ _ hb hc hd
  refine far_flex (T := 3*(step q (k+6)).toNat) (U := 128*(step q (k+6)).toNat)
    (by omega) (local_width hq) ?_ ?_ ?_ ?_ ?_ (odd_flip ho (expanded_step hb))
    (odd_flip ho (expanded_step hc)) <;> unfold expand <;> omega

end Erdos195.Mantissa
