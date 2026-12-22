import Erdos195.ReefRise

/-! # Buying a whole block when comparison prices grow faster than height

The comparison rate can charge t extra height bits in a block of N
digits. A long pulse in the discarded sibling pays this entire charge.
-/

namespace Erdos195.Jetty
open Branch Branch.Grid Reef

structure Boost (M : Budget) (N t : ℕ) : Prop where
  long : 18 ≤ t
  rate : N ≤ t
  exactBlocks : N ∣ t
  gain : ∀ k, 128*Branch.fee M (k+N) ≤ 2^t*(128*Branch.fee M k)

def cap (t : ℕ) := t+t+64

namespace Boost
variable {M : Budget} {j L H : ℤ} {k d n N t : ℕ} {v : Grid M k}

theorem advance (g : Boost M N t) (a : Guide N) (hk : N ∣ k) (s : Stock v n L H d)
    (hd : 16+t ≤ d) (hw : v.w = a.charge (cap t)) (hc : a.cost k v.r ≤ t)
    (hp : 128*Branch.fee M (k+(16+t)) ≤ H) :
    ∃ i, i=k+N ∧ ∃ (w : Grid M i) (Y : ℤ), w.p=v.p ∧ w.w=a.charge (cap t) ∧
      a.cost i w.r ≤ t ∧ 128*Branch.fee M (i+(16+t)) ≤ Y ∧ Stock w n H Y d := by
  have lv : v.Live (16+t) := by
    unfold Live Grid.tax
    rw [hw]
    exact a.charge_live _ _ _ (by unfold cap;omega)
  obtain ⟨j,Y,hY,hy⟩ := leap t s (by omega) (by omega) lv hp
  obtain ⟨z,hz⟩ := a.lift k (v.u j) hk
  rw [show a.cost k (v.u j) = a.cost k v.r from a.translate _ _ _] at hz
  obtain ⟨w,hp',hw',hr,hs⟩ := Reef.skip (N-2) hy (by have := g.rate;omega) (2*z)
  let i := k+1+(N-2+1)
  have he : i=k+N := by unfold i;have := a.size;omega
  refine ⟨i,he,w,Y,hp',hw'.trans hw,?_,?_,hs.trim (by have := g.rate;omega)⟩
  · rw [hr,show (v.down j).u (2*z) = v.u j+2^(k+2)*z by rw [down_u];unfold u;rw [pow_add];ring]
    rw [he]
    exact hz.trans hc
  rw [he,show k+N+(16+t)=k+(16+t)+N by omega]
  exact (g.gain _).trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
      (Nat.le_succ t)) (by have := s.pos;omega)).trans hY))

theorem exhausted (g : Boost M N t) (a : Guide N) (b : ℕ) {B : ℤ}
    (hB : ∀ x : ℤ, B ≤ x → n ≤ v.p x) (hb : B ≤ (k:ℤ)+b)
    (hk : N ∣ k) (s : Stock v n L H d)
    (hd : 16+t ≤ d) (hw : v.w = a.charge (cap t)) (hc : a.cost k v.r ≤ t)
    (hp : 128*Branch.fee M (k+(16+t)) ≤ H) : False := by
  induction b generalizing k v L H with
  | zero =>
    obtain ⟨_,_,_,_,_,_,hh⟩ := s
    obtain ⟨x,hx⟩ := hh 0
    have h₀ : (k:ℤ) < 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
    have := fee_mono v.pos.le (show k ≤ k+(16+t) by omega)
    have := v.enough
    exact not_le_of_gt hx.1 (hB _ (show B ≤ v.u (0+2^d*x) by have := hx.2;omega))
  | succ b ih =>
    obtain ⟨i,hi,w,Y,he,ht,hr,hy,hs⟩ := g.advance a hk s hd hw hc hp
    exact ih (v := w) (by rwa [he]) (by have := a.size;omega)
      (by rw [hi];exact dvd_add hk dvd_rfl) hs ht hr hy

end Boost

end Erdos195.Jetty
