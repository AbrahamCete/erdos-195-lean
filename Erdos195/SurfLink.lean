import Erdos195.SurfPassage

/-! # Supplying long comparisons from an unmasked root -/

namespace Erdos195.Surf
open Flare Outward Shoal Rill

variable {b n B h H k m T L D : ℕ} {E : ℝ} {Z : Stop} {p : Ranking}
  {W x y u s q r : ℤ}

theorem extremes {m : ℕ} (hL : m ≤ L) (ho : mass p T 0 m = 0)
    (he : mass p T (L-m) m = m) :
    (∀ a : ℤ, 0 ≤ a → a < m → T ≤ p a) ∧
    (∀ a : ℤ, (L:ℤ)-m ≤ a → a < L → p a < T) := by
  have one (u i : ℕ) (hi : i < m) :
      mass p T u m = mass p T u i +
        ((if p (↑(u+i)) < T then 1 else 0)+mass p T (u+i+1) (m-1-i)) := by
    have hh := mass_add p T u i (1+(m-1-i))
    rw [show i+(1+(m-1-i))=m by omega,mass_add p T (u+i)] at hh
    rwa [show mass p T (u+i) 1 = (if p (↑(u+i)) < T then 1 else 0) by
      rw [mass,Finset.sum_range_one,Nat.add_zero]] at hh
  constructor
  · intro a ha hb
    have hh := one 0 a.toNat (by omega)
    rw [ho,Nat.zero_add,Int.toNat_of_nonneg ha] at hh
    split at hh <;> omega
  intro a ha hb
  let i := a.toNat-(L-m)
  have hi : i < m := by unfold i;omega
  have hh := one (L-m) i hi
  rw [he,show (↑(L-m+i):ℤ)=a by unfold i;omega] at hh
  have := mass_bound p T (L-m) i
  have := mass_bound p T (L-m+i+1) (m-1-i)
  split at hh <;> omega

theorem Veil.clear (v : Veil p Z (x-100) n h) (hh : price W ≤ 2^h)
    (hw : 10^6 ≤ W) (hp : Function.Injective p) (h4 : FourFree p) (hz : Z.size < 1) :
    Well p (x-100) W 1 := by
  refine ⟨hp,h4,hw,le_rfl,?_⟩
  intro a t ha ht ht' _ hc
  have hu : (2:ℤ)^h ≤ 2^(n+h) := pow_le_pow_right₀ (by decide) (by omega)
  rw [mul_one] at ha ht'
  exact Z.open_zero hz a (v a t 0 (by omega) ht (ht'.trans hh) (Nat.zero_le _)
    (by rwa [pow_zero,mul_one]))

theorem Way.link (v : Way B H h E) (hw : (fan:ℤ)*8^B ≤ W)
    (hh : price W ≤ 2^(h+k)) (hk : 100 ≤ k)
    (hp : Function.Injective p) (h4 : FourFree p)
    (w : Veil p Z (-100) (3*n) (h+k)) (hz : E*fan*Z.size ≤ 1) (hn : B ≤ n) :
    Ticket p 0 (↑(H*8^n : ℕ)) := by
  have hf : (fan:ℤ) = 2^33 := by decide
  have hw' : (fan:ℤ) ≤ W := (le_mul_of_one_le_right (by omega)
    (one_le_pow₀ (by decide : (1:ℤ) ≤ 8) (n := B))).trans hw
  have he := v.positive
  have hz' : Z.size < 1 := by
    have hl := mul_le_mul_of_nonneg_right he Z.size_nonneg
    norm_num [fan] at hz
    linarith [Z.size_nonneg]
  apply ticket_of_connect ((show Veil p Z (0-100) _ _ by rwa [zero_sub]).clear hh
    (by omega) hp h4 hz') hw'
  intro a z q ha hq hq' hd r
  apply band_join (w := 8^B) _ (by positivity) hq hd
  · intro s L hs hl hu ho ht
    obtain ⟨hl',hu'⟩ := extremes hl ho ht
    have hq'' : q*2^h ≤ 2^(h+k) := by
      rw [pow_add,mul_comm (2^h)]
      exact mul_le_mul_of_nonneg_right (hq'.trans
        (hf.le.trans (pow_le_pow_right₀ (by decide) (by omega)))) (by positivity)
    apply v.journey (laneInj hp s hq) (laneFree h4 s q) (Z := Z.pull s q)
      (n := n) (L := L) _ _ hn (by exact_mod_cast hl) (by exact_mod_cast hu)
      (by push_cast at hl';exact hl') (by push_cast at hu';exact hu')
    · apply w.pull hq (by omega) hq''
      rw [zero_sub,mul_neg,pow_add _ (3*n),pow_add _ (3*n)]
      linarith [mul_le_mul_of_nonneg_left hq'' (by positivity : 0 ≤ (2:ℤ)^(3*n))]
    apply le_trans (mul_le_mul_of_nonneg_left (Z.pull_size s hq) (by linarith))
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (q:ℝ) ≤ fan by exact_mod_cast hq') (by linarith)) Z.size_nonneg).trans hz
  push_cast
  exact (mul_le_mul_of_nonneg_right hq' (by positivity)).trans hw

end Erdos195.Surf
