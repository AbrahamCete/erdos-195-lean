import Erdos195.GaleErase

/-! # Near-linear rainbow size and near-square-root step at the same cut -/

namespace Erdos195.Gale
open Erdos195.Squall Finset Filter

def depth (k : ℕ) := 2^k/(2^42*k^7)

/-- The short triples need not have the same steps or even directions
as the members of the rainbow. -/
def Short (p : Ranking) (X T k : ℕ) :=
  ∃ H : ℕ, H^2 ≤ 2^32*k^6*X ∧
    ∀ (E : Finset ℕ) (s : ℕ), 2^32*k^8*(E.card+3*s)^2 ≤ 120^2*X →
      ∃ S : Finset Tile, S.card=s+1 ∧ Pack S E (Shot p X T 1 H)

variable {p : Ranking} {X T k D m B : ℕ}

theorem depth_fit (hk : 7 ≤ k) (hb : B < k^2) :
    Fits (2^k) k B (base k (depth k)) := by
  apply le_trans _ (Nat.mul_div_le (2^k) (2^42*k^7))
  unfold base depth
  rw [←mul_assoc]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ 256*k^2*(32768*k^2)^2*(4*(2*k)) := by
      have := (guard_bound hk).2
      gcongr;omega
    _ ≤ _ := by ring_nf;omega

theorem depth_grows (n : ℕ) : ∀ᶠ k : ℕ in atTop, n ≤ depth k := by
  obtain ⟨J,c⟩ := Billow.margin (2^42*n) 4
  filter_upwards [eventually_ge_atTop (J+1)] with k hk
  have hp : 0 < k := by omega
  unfold depth
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  apply le_trans _ (c k (by omega)).le
  rw [show n*(2^42*k^7)=2^42*n*k^7 by ring,←pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))

theorem Dip.powers (h : Dip p T (2^k) B) (hp : Function.Injective p)
    (h4 : Span.Protected p (↑(2^k:ℕ))) (hb : 0 < B) (hu : B < k^2)
    (hk : 7 ≤ k) (hn : 0 < depth k) :
    Rich p (2^k) T k (depth k) ∧ Short p (2^k) T k := by
  obtain ⟨hg,hg'⟩ := guard_bound hk
  have hf := depth_fit hk hu
  refine ⟨h.rich hp h4 hb (hu.le.trans hg) hn hf,?_⟩
  have hd : 0 < base k (depth k) := by unfold base;positivity
  have hv : Fits (2^k) k B 1 := (Nat.mul_le_mul_left _ hd).trans hf
  obtain ⟨m,q,hs,_,_⟩ := hv.band hb (by decide) (hu.le.trans hg)
  rw [one_mul] at hs
  have hm := q.lower
  rw [one_mul] at hm
  let H := (guard k+1)*m
  refine ⟨H,?_,?_⟩
  · unfold H
    rw [mul_pow,sq m]
    calc
      _ ≤ (32768*k^2)^2*(4*k^2*2^k) := by
        have h₀ : m*m ≤ 4*k^2*2^k := hs.trans (by gcongr)
        have h₁ : guard k+1 ≤ 32768*k^2 := by omega
        exact Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) h₀
      _ = _ := by ring
  · intro E s he
    have hu' : B*k*(2*guard k+2) ≤ 2^16*k^3*B := by
      calc
        _ ≤ B*k*(2*(32768*k^2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have he' : B*k*(2*guard k+2)*(E.card+3*s) ≤ 120*m := by
      apply (Nat.mul_le_mul_right _ hu').trans
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
      calc
        _ = (2^32*k^6*(E.card+3*s)^2*B)*B := by ring
        _ ≤ (2^32*k^6*(E.card+3*s)^2*k^2)*B := by gcongr
        _ = 2^32*k^8*(E.card+3*s)^2*B := by ring
        _ ≤ 120^2*2^k*B := Nat.mul_le_mul_right _ he
        _ = 120^2*(B*2^k) := by ring
        _ ≤ 120^2*(m*m) := Nat.mul_le_mul_left _ hm
        _ = _ := by ring
    obtain ⟨j,hj,e⟩ := q.width
    have h₀ := q.upper
    have h₁ := q.room
    rw [one_mul] at h₀ h₁
    exact h.packing hp h4 hb ⟨by decide,⟨j,hj,by rw [one_mul,e]⟩,by rwa [mul_one],
      by linarith only [h₀,Nat.zero_le (2^k)],by linarith only [h₁,Nat.zero_le (2^k)]⟩ he'

end Erdos195.Gale
