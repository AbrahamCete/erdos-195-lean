import Erdos195.ShoalBasin

/-! # Transport with a variable sequence of losses

Growing the two rows spends an additive series of normalized losses.
The payment for a long final crossing concerns only the top width.
-/

namespace Erdos195.Shoal
open Rill Outward Finset

noncomputable def spent (Q b : ℕ) (d : ℕ → ℕ) (k : ℕ) : ℝ :=
  ∑ i ∈ Ico b k, (Q:ℝ)*(d i)/(Q:ℝ)^i

structure Carry (Q b n H : ℕ) (d : ℕ → ℕ) : Prop where
  big : 1 < Q
  base : b ≤ n
  grow : 32 * spent Q b d (n+1) ≤ 1
  last : 32*H*d n ≤ Q^n

variable {Q b n H L T k : ℕ} {d : ℕ → ℕ} {p : Ranking}

theorem Carry.bound (h : Carry Q b n H d) (hk : k ≤ n+1) :
    32 * spent Q b d k ≤ 1 := by
  refine le_trans ?_ h.grow
  unfold spent
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico (le_refl b) hk) (fun _ _ _ => by positivity)) (by norm_num)

theorem Carry.row (h : Carry Q b n H d) (hk : b ≤ k) (hm : k ≤ n) :
    32*Q*d k ≤ Q^k := by
  have hp := h.big
  have hh := h.bound (Nat.succ_le_succ hm)
  rw [spent,sum_Ico_succ_top hk] at hh
  have hv : 32*((Q:ℝ)*(d k)/(Q:ℝ)^k) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (sum_nonneg (fun _ _ => by positivity))) (by norm_num)).trans hh
  rw [←mul_div_assoc,div_le_iff₀ (by positivity),one_mul,← mul_assoc] at hv
  exact_mod_cast hv

private theorem strips (h : Carry Q b n H d) (hk : b ≤ k) (hm : k ≤ n)
    (hl : Q^k ≤ L) (hs : ∀ i, b ≤ i → i ≤ n → Step p T (Q^i) (d i))
    (hf : mass p T 0 (Q^b) = 0) (hb : mass p T (L-Q^b) (Q^b) = Q^b) :
    (mass p T 0 (Q^k):ℝ) ≤ spent Q b d k*(Q:ℝ)^k ∧
    (Q:ℝ)^k ≤ (mass p T (L-Q^k) (Q^k):ℝ) + spent Q b d k*(Q:ℝ)^k := by
  have hq := h.big
  induction k, hk using Nat.le_induction with
  | base => simp [spent,hf,hb]
  | succ k hk ih =>
    obtain ⟨hl',hu'⟩ := ih (by omega)
      ((Nat.pow_le_pow_right (by omega) (by omega : k ≤ k+1)).trans hl)
    have h₁ := (hs k hk (by omega)).front 0 Q
    have h₂ := (hs k hk (by omega)).back (L-Q*Q^k) Q
    rw [pow_succ'] at hl
    rw [Nat.sub_add_cancel hl] at h₂
    have eq : spent Q b d (k+1)*(Q:ℝ)^(k+1) =
        Q*(spent Q b d k*(Q:ℝ)^k+(Q:ℝ)*d k) := by
      unfold spent;rw [sum_Ico_succ_top hk,pow_succ]
      field_simp
    rw [eq,pow_succ',pow_succ']
    have hv : (mass p T 0 (Q*Q^k):ℝ) ≤
        (Q:ℝ)*((mass p T 0 (Q^k):ℝ)+(Q:ℝ)*d k) := by exact_mod_cast h₁
    have hw : (Q:ℝ)*mass p T (L-Q^k) (Q^k) ≤
        (mass p T (L-Q*Q^k) (Q*Q^k):ℝ)+(Q:ℝ)*((Q:ℝ)*d k) := by exact_mod_cast h₂
    exact ⟨hv.trans (by gcongr),by linarith [mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ (Q:ℝ))]⟩


private theorem fit (h : Carry Q b n H d) (hl : Q^b ≤ L) (hu : L ≤ H*Q^n) :
    ∃ k, b ≤ k ∧ k ≤ n ∧ Q^k ≤ L ∧ 32*(L/Q^k)*d k ≤ Q^k := by
  have hq := h.big
  by_cases hv : Q^n ≤ L
  · have hh : L/Q^n ≤ H := by
      exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans hu) (by positivity)
    exact ⟨n,h.base,le_rfl,hv,(by gcongr : 32*(L/Q^n)*d n ≤ 32*H*d n).trans h.last⟩
  let k := Nat.log Q L
  have hk : b ≤ k := Nat.le_log_of_pow_le hq hl
  have hm : Q^k ≤ L :=
    Nat.pow_log_le_self _ ((lt_of_lt_of_le (by positivity : 0 < Q^b) hl).ne')
  have he : k ≤ n := by
    by_contra! hh
    exact hv ((Nat.pow_le_pow_right (by omega) hh.le).trans hm)
  have ht : L < Q^(k+1) := Nat.lt_pow_succ_log_self hq _
  rw [pow_succ'] at ht
  have hh : L/Q^k < Q := (Nat.div_lt_iff_lt_mul (by positivity)).mpr ht
  exact ⟨k,hk,he,hm,(Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh.le)).trans
    (h.row hk he)⟩

theorem Carry.transport (h : Carry Q b n H d) (hl : Q^b ≤ L) (hu : L ≤ H*Q^n)
    (hs : ∀ i, b ≤ i → i ≤ n → Step p T (Q^i) (d i))
    (hf : mass p T 0 (Q^b) = 0) (hb : mass p T (L-Q^b) (Q^b) = Q^b) : False := by
  obtain ⟨k,hk,hkn,hm,hd⟩ := fit h hl hu
  obtain ⟨ha,hc⟩ := strips h hk hkn hm hs hf hb
  have hh := hs k hk hkn
  have hq := h.big
  have hp : 0 < Q^k := by positivity
  have hv := mul_le_mul_of_nonneg_right (h.bound (by omega : k ≤ n+1))
    (by positivity : 0 ≤ (Q:ℝ)^k)
  have h₁ : 32*mass p T 0 (Q^k) ≤ Q^k := by
    exact_mod_cast (by linarith : 32*(mass p T 0 (Q^k):ℝ) ≤ (Q:ℝ)^k)
  have h₂ : 31*Q^k ≤ 32*mass p T (L-Q^k) (Q^k) := by
    exact_mod_cast (by linarith : 31*(Q:ℝ)^k ≤ 32*(mass p T (L-Q^k) (Q^k):ℝ))
  let u := (L-Q^k)/Q^k
  have hu' : u ≤ L/Q^k := Nat.div_le_div_right (by omega)
  have hl' : 32*(u*d k) ≤ Q^k := by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hu')).trans hd
  have he : u*Q^k ≤ L-Q^k := Nat.div_mul_le_self _ _
  have ht : L-Q^k ≤ u*Q^k+Q^k := by
    have := (Nat.div_lt_iff_lt_mul hp).mp (show (L-Q^k)/Q^k < u+1 by unfold u;omega)
    rw [add_mul,one_mul] at this;omega
  have h₃ := enclose p T he ht
  have h₄ := hh.pass 0 u
  rw [zero_add] at h₄
  have h₅ := hh (u*Q^k)
  have h₆ := h.row hk hkn
  rw [mul_assoc] at h₆
  have := Nat.le_mul_of_pos_left (d k) (show 0<Q by omega)
  omega

end Erdos195.Shoal
