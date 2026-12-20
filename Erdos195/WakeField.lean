import Erdos195.WakeLine

/-! # The common range from depth `2s+18` to depth `2^s` -/

namespace Erdos195.Wake
open Tide Finset Beacon

noncomputable section

def field (s : ℕ) := Ico (s+s+18) (2^s)
def energy (p : Ranking) (s : ℕ) := ∑ k ∈ field s, price p s s k
def ceiling (K : ℕ) : ℝ := 786432 * (1 + 768*(K:ℝ))

variable {p : Ranking} {s K a b : ℕ}

theorem part (p : Ranking) (ha : s+s+18 ≤ a) (hb : b ≤ 2^s) :
    ∑ k ∈ Ico a b, price p s s k ≤ energy p s := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => price_nonneg ..)
  intro k hk
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  exact mem_Ico.mpr ⟨by omega,by omega⟩

theorem path {v : ℕ → ℕ} (p : Ranking) (hv : Monotone v) (a N s : ℕ) :
    ∑ j ∈ range N, ∑ k ∈ Ico (v (a+j)) (v (a+j+1)), price p s s k =
      ∑ k ∈ Ico (v a) (v (a+N)), price p s s k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,← Nat.add_assoc]
    exact sum_Ico_consecutive _ (hv (by omega)) (hv (by omega))

theorem trail {v : ℕ → ℕ} {N : ℕ} (hp : Function.Injective p) (h : RayFree p)
    (hs : 0 < s) (hv : Monotone v) (ha : s+s+18 ≤ v 0) (hb : v N ≤ 2^s)
    (T : ℕ → ℕ) :
    ∑ j ∈ range N,
      |Outward.density p (T j) (2^(v j)) - Outward.density p (T j) (2^(v (j+1)))| ≤
      energy p s := by
  have he := path p hv 0 N s
  simp only [zero_add] at he
  refine le_trans ?_ (part p ha hb)
  rw [← he]
  exact sum_le_sum fun j hj => travel hp h hs (ha.trans (hv (Nat.zero_le _)))
    (hv (by omega)) ((hv (mem_range.mp hj)).trans hb) _

private theorem scale_bound {D : ℝ} (hd : 0 ≤ D) (hs : 0 < s)
    (hl : load p (field s) (s+s+s+3) ≤ (↑(s+s+s+3:ℕ):ℝ)*D) :
    energy p s ≤ 786432*(1+768*D) := by
  apply le_trans (epoch p s s (field s))
  unfold allowance
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · rw [div_le_iff₀ (by positivity),one_mul]
    have hc : (field s).card ≤ 2^s := by rw [field,Nat.card_Ico]; exact Nat.sub_le _ _
    exact_mod_cast hc
  · rw [div_le_iff₀ (by positivity)]
    have hh : (↑(s+s+s+3:ℕ):ℝ) ≤ 6*s := by exact_mod_cast (show s+s+s+3 ≤ 6*s by omega)
    linarith only [hl,mul_le_mul_of_nonneg_right hh hd]

theorem budget (h : AtNodes (Few K) p) (hs : 0 < s) :
    energy p s ≤ ceiling K :=
  scale_bound (Nat.cast_nonneg K) hs (bounded h _ _)

/-- An energetic epoch supplies a long uniform packet, without
assuming any global bound on the number of turns. -/
theorem line (hp : Function.Injective p) (h : RayFree p) (hs : 0 < s) :
    ∃ j < s+s+s+3, ∃ r : ℤ, ∃ E : Finset ℤ,
      (∀ x ∈ E, x%(2^j) = r ∧ ∃ k ∈ field s, (2:ℤ)^k ≤ x ∧ x ≤ 9*2^k) ∧
      Mono p (2^j) E ∧ DisjointAt (2^j) E ∧ energy p s ≤ ceiling (2*E.card) := by
  obtain ⟨j,hj,r,E,he,hm,hd,hc⟩ := pack hp h (field s) (show 0 < s+s+s+3 by omega)
  refine ⟨j,hj,r,E,he,hm,hd,scale_bound (Nat.cast_nonneg (2*E.card)) hs ?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]; linarith only [hc]

end
end Erdos195.Wake
