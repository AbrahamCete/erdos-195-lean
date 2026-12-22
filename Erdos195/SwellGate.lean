import Erdos195.SwellCapital

/-! # The eight-site test supplies all the required bridge comparisons -/

namespace Erdos195.Swell
open Shoal Rill Flare Outward

variable {Γ : ℕ → ℕ} {b h n T L D : ℕ} {p : Ranking} {B : Tags}
    {x y s q m : ℤ} {E α : ℝ}

theorem extremes (hL : 8 ≤ L) (ho : mass p T 0 8 = 0)
    (he : mass p T (L-8) 8 = 8) :
    (∀ a : ℤ, 0 ≤ a → a < 8 → (T:ℤ) ≤ p a) ∧
    (∀ a : ℤ, (L:ℤ)-8 ≤ a → a < L → (p a:ℤ) < T) := by
  have one (u i : ℕ) (hi : i < 8) :
      mass p T u 8 = mass p T u i +
        ((if p (↑(u+i)) < T then 1 else 0)+mass p T (u+i+1) (7-i)) := by
    have hh := mass_add p T u i (1+(7-i))
    rw [show i+(1+(7-i))=8 by omega,mass_add p T (u+i)] at hh
    rwa [show mass p T (u+i) 1 = (if p (↑(u+i)) < T then 1 else 0) by
      rw [mass,Finset.sum_range_one,Nat.add_zero]] at hh
  constructor
  · intro a ha hb
    have hh := one 0 a.toNat (by omega)
    rw [ho,Nat.zero_add,Int.toNat_of_nonneg ha] at hh
    split at hh <;> omega
  intro a ha hb
  let i := a.toNat-(L-8)
  have hi : i < 8 := by unfold i;omega
  have hh := one (L-8) i hi
  rw [he,show (↑(L-8+i):ℤ)=a by unfold i;omega] at hh
  have := mass_bound p T (L-8) i
  have := mass_bound p T (L-8+i+1) (7-i)
  split at hh <;> omega

theorem Pool.transport (w : Pool (n+1) p m α) (ha : α ≤ 1/32)
    (hd : 4*(D:ℝ) ≤ factor^n*m)
    (hL : 8 ≤ L) (hu : L ≤ D) (ho : mass p T 0 8 = 0)
    (he : mass p T (L-8) 8 = 8) : False := by
  obtain ⟨hl,hh⟩ := extremes hL ho he
  have hv := w.passage (L := L) ha (by omega) hl hh
  rw [Int.cast_natCast] at hv
  exact not_lt.mpr ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by norm_num)).trans hd) hv

private theorem wsize : (↑fan:ℤ)*8 = 2^36 := by decide

private theorem ready (hp : Function.Injective p) (h4 : FourFree p)
    (w : Filed p B (x-100) n (h+100)) (he : B 0 = ∅) :
    Well p (x-100) (2^36) 1 := by
  refine ⟨hp,h4,by decide,le_rfl,?_⟩
  intro a t ha ht ht' _ hc
  have h₁ : price (2^36) ≤ 2^(h+100) :=
    (show price (2^36) ≤ 2^100 by decide).trans (pow_le_pow_right₀ (by decide) (by omega))
  have h₂ : (2:ℤ)^(h+100) ≤ 2^(n+(h+100)) := pow_le_pow_right₀ (by decide) (by omega)
  rw [mul_one] at ha ht'
  obtain ⟨_,hh,_⟩ := w a t 0 (by omega) ht (ht'.trans h₁)
    (Nat.zero_le _) (by rwa [pow_zero,mul_one])
  simp [he] at hh

theorem Office.ticket (v : Office Γ b h E) (hp : Function.Injective p) (h4 : FourFree p)
    (hs : Small Γ B (256*E*fan)) (he : B 0 = ∅)
    (hB : Filed p B (x-100) (bits b (n+1)) (h+100))
    (hd : 4*(D:ℝ) ≤ factor^n*((2:ℤ)^bits b (n+1):ℤ)) : Ticket p x D := by
  apply ticket_of_connect (ready hp h4 hB he) (by have := wsize;omega)
  intro y z f hy hf hf' hz r
  apply band_join (w := 8) (by rw [←wsize];gcongr;omega) (by decide) hf hz
  intro s L hs' hL hu
  have hv : Small Γ (pull B s f) (256*E) := lighter hs hf (by linarith [v.price])
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hf') (by linarith [v.price]))
  have hf'' : f*2^h ≤ 2^(h+100) := by
    rw [pow_add,mul_comm (2^h)]
    exact mul_le_mul_of_nonneg_right (hf'.trans (by decide)) (by positivity)
  have hb : Filed (lane p s f) (pull B s f) 0 (bits b (n+1)) h := by
    apply hB.project hf (by omega) hf''
    rw [zero_sub,mul_neg,pow_add _ (bits b (n+1)),pow_add _ (bits b (n+1))]
    linarith [mul_le_mul_of_nonneg_left hf'' (by positivity : 0 ≤ (2:ℤ)^bits b (n+1))]
  obtain ⟨_,ha,w⟩ := v.pool (laneInj hp _ hf) (laneFree h4 _ _) hv hb
  exact w.transport ha hd hL hu

end Erdos195.Swell
