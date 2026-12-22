import Erdos195.SwellPassage
import Erdos195.ShoalBreak

/-! # Records stay local under projection and restriction -/

namespace Erdos195.Swell
open Shoal Flare Tide Rill Finset

def Filed (p : Ranking) (B : Tags) (O : ℤ) (n h : ℕ) :=
  ∀ a z : ℤ, ∀ i : ℕ, O-2^(n+h) ≤ a → 0 < z → z ≤ 2^h → i ≤ n+h →
    Desc p a (z*2^i) → ∃ b ∈ B i, 2^i ∣ a-b

variable {p : Ranking} {B : Tags} {O O' s f r : ℤ} {n h k i j : ℕ}
    {Γ : ℕ → ℕ} {E V : ℝ}

theorem Filed.project (w : Filed p B O n h) (hf : 0 < f) (hi : i+j ≤ n+h)
    (hu : f*2^j ≤ 2^h) (hs : O-2^(n+h) ≤ s+f*(O'-2^(i+j))) :
    Filed (lane p s f) (pull B s f) O' i j := by
  intro a z l ha hz hb hl hd
  have he : Desc p (s+f*a) (f*z*2^l) := by
    unfold Desc lane at hd
    unfold Desc
    ring_nf at hd ⊢
    exact hd
  obtain ⟨b,hb,hb'⟩ := w _ _ _
    (hs.trans (by gcongr)) (mul_pos hf hz) ((mul_le_mul_of_nonneg_left hb hf.le).trans hu)
    (hl.trans hi) he
  obtain ⟨x,hx,hx'⟩ := pulled (s := s) (r := a) (a := 0) hf le_rfl hb
    (by simpa only [mul_zero,add_zero] using hb')
  exact ⟨x,hx,by rw [←neg_sub];exact dvd_neg.mpr hx'⟩

theorem Filed.restrict (w : Filed p B 0 (k+i) h) (hr : 0 ≤ r) :
    Filed (lane p r (2^k)) (shade B k r) 0 i h := by
  intro a z l ha hz hb hl hd
  have he : Desc p (2^k*a+r) (z*2^(k+l)) := by
    unfold Desc lane at hd
    unfold Desc
    rw [pow_add]
    ring_nf at hd ⊢
    exact hd
  have lo : 0-2^(k+i+h) ≤ 2^k*a+r := by
    rw [add_assoc,pow_add]
    linarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (2:ℤ)^k)]
  obtain ⟨_,hg,hg'⟩ := w _ _ _ lo hz hb (by omega) he
  exact in_shade hg hg'

theorem lighter (w : Small Γ B E) (hf : 0 < f)
    (hv : 0 ≤ V) (he : V*f ≤ E) : Small Γ (pull B s f) V := by
  intro S
  have hh (i : ℕ) : loadAt Γ (pull B s f) i ≤ f*loadAt Γ B i := by
    have hu : (volume (pull B s f) i:ℝ) ≤ f*(volume B i:ℝ) := by
      have hh := pull_size (B := B) (k := i) (s := s) hf
      have h₀ : (f.toNat:ℝ) = f := by exact_mod_cast Int.toNat_of_nonneg hf.le
      rw [←h₀];exact_mod_cast hh
    unfold loadAt
    rw [←mul_div_assoc,mul_left_comm (f:ℝ)]
    gcongr
  have ht := sum_le_sum (s := S) (fun i _ => hh i)
  rw [←mul_sum] at ht
  apply le_trans (mul_le_mul_of_nonneg_left ht hv)
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right he
    (sum_nonneg fun _ _ => loadAt_nonneg _ _ _)).trans (w S)

end Erdos195.Swell
