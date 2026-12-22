import Erdos195.SailMarch

/-!
# A summable loss law leaves no surviving column mass

All fractions in one finite walk use the same precision, chosen only
after the last octave is known. No assumption on rank growth is used.
-/

namespace Erdos195.Sail
open Surf Finset Filter

def Stairs (p : Ranking) (Z : Stop) (c K : ℕ) (f : ℕ → ℝ) :=
  ∀ m ≥ K, ∀ D ≥ m, ∀ T, frac D (Held p Z D T c m) ≤
    frac D (Held p Z D T c (m+1)) + f m

variable {p : Ranking} {Z : Stop} {c K : ℕ} {f : ℕ → ℝ}

theorem Stairs.telescope (h : Stairs p Z c K f) (T D m : ℕ) (hd : m+K ≤ D) :
    frac D (Held p Z D T c K) ≤ frac D (Held p Z D T c (m+K)) +
      ∑ i ∈ range m, f (i+K) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₀ := h (m+K) (by omega) D (by omega) T
    rw [sum_range_succ,show m+1+K=m+K+1 by omega,←add_assoc,add_right_comm]
    exact (ih (by omega)).trans (add_le_add_left h₀ _)

private theorem band (c m : ℕ) (u : ℤ) :
    2^m ≤ (stage c m u).natAbs ∧ (stage c m u).natAbs ≤ 4*2^m := by
  have hh := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (Nat.sub_le m c)
  have := Int.emod_nonneg u (show (2:ℤ)^(m-c) ≠ 0 by positivity)
  have := Int.emod_lt_of_pos u (show (0:ℤ)<2^(m-c) by positivity)
  have h₀ : (0:ℤ) < 2^m := by positivity
  have : ((2^m:ℕ):ℤ)=2^m := by push_cast;rfl
  unfold stage;omega

theorem Stairs.accumulate (hp : Function.Injective p) (h : Stairs p Z c K f) :
    ∃ m : ℕ, 1-2*Z.size ≤ ∑ i ∈ range m, f (i+K) := by
  obtain ⟨T,ht⟩ := horizon p (4*2^K)
  obtain ⟨m,hm⟩ := radius hp T
  let D := m+K
  have hz : frac D (Held p Z D T c (m+K)) = 0 := by
    apply frac_none
    intro x _ hx
    apply hx.2.not_ge
    exact hm _ (le_trans (by have := Nat.lt_two_pow_self (n := m+K);omega)
      (band c (m+K) x).1)
  have h₁ : 1 ≤ frac D (Held p Z D T c K) + 2*Z.size := by
    have hu := frac_union D (Held p Z D T c K) ((Z.halo 2).mark D)
    rw [frac_all (fun x _ => or_iff_not_imp_right.mpr
      fun op => ⟨op,ht _ (band c K x).2⟩)] at hu
    exact hu.trans (add_le_add_right (((Z.halo 2).share_size D).trans
      (Z.maximal (by norm_num))) _)
  have hh := h.telescope T D m le_rfl
  rw [hz] at hh
  exact ⟨m,by linarith⟩

theorem Stairs.mass (hp : Function.Injective p) (h : Stairs p Z c K f)
    (hf : ∀ i, 0 ≤ f i) (hs : Summable f) : 1 ≤ 2*Z.size := by
  by_contra! hbad
  obtain ⟨b,hb⟩ := eventually_atTop.1
    ((tendsto_sum_nat_add f).eventually (gt_mem_nhds (sub_pos.mpr hbad)))
  have ht : Stairs p Z c (b+K) f := fun m hm => h m (by omega)
  obtain ⟨m,hm⟩ := ht.accumulate hp
  have hl := ((summable_nat_add_iff (b+K)).mpr hs).sum_le_tsum (range m)
    (fun _ _ => hf _)
  exact (not_le_of_gt (hb (b+K) (by omega))) (hm.trans hl)

end Erdos195.Sail
