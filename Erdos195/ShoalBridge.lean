import Erdos195.ShoalCarry
import Erdos195.ShoalJet
import Erdos195.RillBridge

/-! # Issuing a ticket from a small list of tags -/

namespace Erdos195.Shoal
open Rill Flare

structure Kit (J Q R b h : ℕ) where
  Z : ℤ
  W : ℤ
  big : 1 < Q
  width : Q=2^J
  words : (J+1)^2 ≤ R
  base : 2 ≤ R
  fee : 100*(2^J+18) ≤ Z
  start : (fan:ℤ)*Q^b ≤ W
  large : 10^6 ≤ Z
  main : fan*price Z ≤ (2:ℤ)^h
  ground : price W ≤ (2:ℤ)^h

def damage (J Q R h : ℕ) (u : ℕ → ℕ) (B : Tags) (i : ℕ) :=
  R^(u i)*(Q^(i-u i)+Q*fan*volume B (J*i+h))

variable {J Q R b h H n : ℕ} {u : ℕ → ℕ} {p : Ranking} {B : Tags} {O x y q : ℤ}

private theorem Basin.bridge (v : Kit J Q R b h) (w : Basin p B O v.Z (J*n) h)
    (hu : ∀ i, u i ≤ i) (hd : Carry Q b n H (damage J Q R h u B))
    (ho : O ≤ x) (hq : 0 < q) (hb : q ≤ fan) (he : y-x ≤ ↑(H*Q^n)) (r : ℤ) :
    Connect p x y v.W q r := by
  have ht := v.big
  apply band_join (w := Q^b) _ (by positivity) hq he
  · intro a L ha hl hv
    apply hd.transport hl hv
    intro i _ hi
    exact (w.restrict (Nat.mul_le_mul_left J hi)).step (by omega) hq hb
      v.fee v.width v.words v.base (hu i) _
  push_cast
  exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans v.start

theorem ticket_of_connect {W D : ℤ} (band : Well p (x-100) W 1) (hw : ↑fan ≤ W)
    (bridge : ∀ {a z q : ℤ}, x-100 ≤ a → 0 < q → q ≤ fan → z-a ≤ D → ∀ r,
      Connect p a z W q r) : Ticket p x D := by
  have hg : jump=4294967296 := by decide
  have hf : fan=8589934592 := by decide
  have c := band.ground (H := W) (by omega) le_rfl
  refine ⟨⟨⟨band.ground (by positivity) (by norm_num;omega),band.inj⟩,?_,?_⟩,?_,?_⟩
  · intro a z g ha hz ht hp h₁ h₂ h₃
    exact (bridge ha (q := 2*g) (by omega) (by omega) ht (z-g)).arriving
      c ha hz hp h₁ h₂ (by omega)
  · intro a z g ha hz ht hp h₁ h₂ h₃
    exact (bridge ha (q := 2*g) (by omega) (by omega) ht (a+g)).leaving
      c ha hz hp h₁ h₂ (by omega)
  · have hh := (c.patch x (by omega)).either (a := x) (by omega)
      (by omega : 0 < jump) (by omega)
    rwa [show x+2*jump=x+jump+jump by ring] at hh
  intro z hz ht hp
  exact (bridge (by omega : x-100 ≤ x) (q := 2*jump)
    (by omega) (by omega) ht (x+jump)).leaving
    c (by omega) hz hp (by omega) (by omega) (by omega)

theorem Basin.ticket (v : Kit J Q R b h) (w : Basin p B (x-100) v.Z (J*n) h)
    (hu : ∀ i, u i ≤ i) (hd : Carry Q b n H (damage J Q R h u B))
    (he : B 0 = ∅) : Ticket p x ↑(H*Q^n) := by
  have hf : fan=8589934592 := by decide
  have hw : 8589934592 ≤ v.W := by
    have := v.big
    have hh := v.start
    rw [hf] at hh
    exact (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by omega : 1 ≤ (Q:ℤ)) (n := b))).trans hh
  have band : Well p (x-100) v.W 1 := by
    refine ⟨w.inj,w.free,by omega,le_rfl,?_⟩
    intro a t ha ht ht' _ hc
    have h₁ := v.ground
    have h₂ : (2:ℤ)^h ≤ 2^(J*n+h) := pow_le_pow_right₀ (by decide) (by omega)
    rw [mul_one] at ha ht'
    obtain ⟨e,he',_⟩ := w.record a t 0 (by omega) ht (by omega)
      (Nat.zero_le _) (by rwa [pow_zero,mul_one])
    simp [he] at he'
  apply ticket_of_connect band (by omega)
  exact fun ha hq hb he => w.bridge v hu hd ha hq hb he

end Erdos195.Shoal
