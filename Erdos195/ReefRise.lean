import Erdos195.ReefBlock
import Erdos195.ShoalBank

/-! # No bounded chronological cut can support the guided descent -/

namespace Erdos195.Reef
open Beacon Chord Branch Branch.Grid

variable {N k d n : ℕ} {C L H B : ℤ} {v : Grid (bill C) k}

/-- Each step keeps the original clock and the original cut. -/
theorem exhausted (a : Guide N) (b : ℕ) (hB : ∀ x : ℤ, B ≤ x → n ≤ v.p x)
    (hb : B ≤ (k:ℤ)+b) (hk : N ∣ k) (s : Stock v n L H d)
    (hd : 16+N ≤ d) (hw : v.w = a.tax) (hc : a.cost k v.r ≤ 10*N)
    (hp : 128*fee (bill C) (k+(16+N)) ≤ H) : False := by
  induction b generalizing k v L H with
  | zero =>
    obtain ⟨_,_,_,_,_,_,hh⟩ := s
    obtain ⟨x,hx⟩ := hh 0
    have h₀ : (k:ℤ) < 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
    have := fee_mono v.pos.le (show k ≤ k+(16+N) by omega)
    have := v.enough
    exact not_le_of_gt hx.1 (hB _ (show B ≤ v.u (0+2^d*x) by have := hx.2;omega))
  | succ b ih =>
    obtain ⟨i,hi,w,Y,he,ht,hr,hy,hs⟩ := stride a hk s hd hw hc hp
    exact ih (v := w) (by rwa [he]) (by have := a.size;omega)
      (by rw [hi];exact dvd_add hk dvd_rfl) hs ht hr hy

/-- At the start we need not obey any digit restrictions. Grow the
depth by one per level and stop at an aligned boundary. -/
theorem prime (a : Guide N) (b : ℕ) (hb : k+b=10*N) (s : Stock v n L H d)
    (hd : 16 ≤ d) (hd' : 16+N ≤ d+b) (hw : v.w = a.tax)
    (hp : 128*fee (bill C) (k+(16+N)) ≤ H) : False := by
  induction b generalizing k v L H d with
  | zero =>
    obtain ⟨B,hB⟩ := prior v.east.inj n
    exact exhausted a B.toNat hB (by omega)
      (by rw [show k=10*N by omega];exact dvd_mul_left _ _) s (by omega)
      hw ((a.bound _ _).trans (by omega)) hp
  | succ b ih =>
    have lv : v.Live (16+1) := by
      unfold Live Grid.tax
      rw [hw]
      exact a.live _ _ _ (by have := a.bound k v.r;unfold Guide.cap;omega)
    have := a.size
    have := fee_mono v.pos.le (show k+(16+1) ≤ k+(16+N) by omega)
    obtain ⟨j,Z,hZ,hz⟩ := leap 1 s hd (by omega) lv (by omega)
    refine ih (v := v.down j) (by omega) (hz.trim (show d+1 ≤ _ by omega))
      (by omega) (by omega) hw ?_
    rw [raise]
    norm_num at hZ ⊢
    have := s.pos
    omega

theorem limit (a : Guide N) (v : Grid (bill C) k) (m : ℕ) (hk : k+m=9)
    (hw : v.w = a.tax) : v.Ring m := by
  induction m generalizing k with
  | zero =>
    refine ⟨128*fee (bill C) (k+(16+N)),fun n L H s => ?_⟩
    have := a.size
    exact lt_of_not_ge (prime a (10*N-k) (by omega) s (by decide) (by omega) hw)
  | succ m ih => exact fun j _ => ih _ (by omega) hw

/-- No sum bound and no smallness of the exceptional set is needed. -/
theorem overrun {p : Ranking} (a : Guide N) (hC : 10^26 ≤ C)
    (e : Shoal.Local p (bill C) a.tax)
    (w : Shoal.Local (Beacon.rev p) (bill C) a.rev.tax) : False := by
  have hh : Shoal.Local (Beacon.rev (Beacon.rev p)) (bill C) (reverse a.rev.tax) := by
    rw [show Beacon.rev (Beacon.rev p) = p by funext x;simp [Beacon.rev],
      show reverse a.rev.tax = a.tax by rw [a.rev_tax];funext k r;simp [reverse]]
    exact e
  let v : Grid (bill C) 0 := ⟨p,0,hC,a.tax,e.grant w,w.grant hh⟩
  exact v.crash (a.live 0 28 0 (by rw [a.zero];have := a.size;unfold Guide.cap;omega))
    (limit a v 9 rfl rfl) (limit a.rev v.flip 9 rfl rfl)

end Erdos195.Reef
