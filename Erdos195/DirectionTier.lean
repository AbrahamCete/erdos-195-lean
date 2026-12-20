import Erdos195.DirectedWindow
import Mathlib.Tactic.Linarith

/-!
# Seven consecutive dyadic levels suffice for a parity sandwich

The dilation certificate can be applied on any affine copy of its
116-point interval with step not divisible by four. The largest
internal step in a three-term progression is 57, so it is enough
to check the original relation on steps not divisible by 128.
-/

namespace Erdos195
namespace Direction

structure Tier (R : RelationZ) (L H : ℤ) : Prop extends Line R where
  falling : ∀ a d : ℤ, L ≤ a → 0 < d → d%128 ≠ 0 → a+2*d ≤ H →
    R (a+2*d) (a+d) → R (a+d) a → False
  rising : ∀ a d : ℤ, L ≤ a → 0 < d → d%128 ≠ 0 → a+3*d ≤ H →
    R a (a+d) → R (a+d) (a+2*d) → R (a+2*d) (a+3*d) → False

namespace Tier

open Directional

variable {R : RelationZ} {L H a d : ℤ}

theorem restrict (w : Tier R L H) {A B : ℤ} (h₁ : L ≤ A) (h₂ : B ≤ H) :
    Tier R A B :=
  ⟨w.toLine,fun x d hx hd he hy => w.falling x d (h₁.trans hx) hd he (hy.trans h₂),
    fun x d hx hd he hy => w.rising x d (h₁.trans hx) hd he (hy.trans h₂)⟩

theorem dual (w : Tier R L H) : Tier (fun x y => R (-y) (-x)) (-H) (-L) := by
  refine ⟨w.toLine.rev.pull (s := fun x => -x) (fun _ _ he => neg_injective he),?_,?_⟩
  · intro x t hx ht he hu h₀ h₁
    have hp := w.falling (-(x+2*t)) t (by omega) ht he (by omega)
    rw [show -(x+2*t)+2*t = -x by omega,show -(x+2*t)+t = -(x+t) by omega] at hp
    exact hp h₁ h₀
  · intro x t hx ht he hu h₀ h₁ h₂
    have hp := w.rising (-(x+3*t)) t (by omega) ht he (by omega)
    rw [show -(x+3*t)+3*t = -x by omega, show -(x+3*t)+2*t = -(x+t) by omega,
      show -(x+3*t)+t = -(x+2*t) by omega] at hp
    exact hp h₂ h₁ h₀

private theorem odd (hd : d%2 = 1) (k : ℕ) {t : ℤ}
    (h : (2:ℤ)^k ∣ d*t) : (2:ℤ)^k ∣ t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at h ⊢
    have hh := dvd_trans (dvd_mul_right _ _) h
    have he := Int.emod_eq_zero_of_dvd hh
    rw [Int.mul_emod,hd,one_mul] at he
    have ht : t = 2*(t/2) := by omega
    rw [ht,show d*(2*(t/2))=2*(d*(t/2)) by ring] at h
    exact ht.symm ▸ mul_dvd_mul_left 2 (ih ((mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp h))

private theorem bound {t : ℤ} (he : d%4 ≠ 0) (ht : 0 < t) (ht' : t ≤ 57) :
    (d*t)%128 ≠ 0 := by
  intro hh
  have hh' : (128:ℤ) ∣ d*t := by omega
  by_cases ho : d%2=1
  · have := odd ho 7 (t := t) hh'
    norm_num at this
    omega
  · have h₀ : (64:ℤ) ∣ d/2*t := by
      apply (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp
      rw [← mul_assoc,show 2*(d/2)=d by omega]
      exact hh'
    have := odd (d := d/2) (by omega) 6 h₀
    norm_num at this
    omega

theorem slice (w : Tier R L H) (hd : 0 < d) (he : d%4 ≠ 0)
    (hl : L ≤ a-56*d) (hu : a+59*d ≤ H) :
    Window (fun i j => R (a+d*i) (a+d*j)) (-56) 59 := by
  refine ⟨w.toLine.pull (s := fun i => a+d*i)
    (fun _ _ h => mul_left_cancel₀ hd.ne' (add_left_cancel h)),?_,?_⟩
  · intro y t hy ht hh
    have hy' : L ≤ a+d*y := by nlinarith
    have hh' : a+d*y+2*(d*t) ≤ H := by nlinarith
    convert w.falling (a+d*y) (d*t) hy' (by positivity) (bound he ht (by omega)) hh'
      using 1 <;> ring_nf
  · intro y t hy ht hh
    have hy' : L ≤ a+d*y := by nlinarith
    have hh' : a+d*y+3*(d*t) ≤ H := by nlinarith
    convert w.rising (a+d*y) (d*t) hy' (by positivity) (bound he ht (by omega)) hh'
      using 1 <;> ring_nf

theorem either (w : Tier R L H) (hl : L ≤ a) (hd : 0 < d) (he : d%4 ≠ 0) (hu : a+2*d ≤ H) :
    R a (a+d) ∨ R (a+d) (a+2*d) := by
  by_contra hn
  obtain ⟨ha,hb⟩ := not_or.mp hn
  exact w.falling a d hl hd (by omega) hu ((w.total (by omega : a+d ≠ a+2*d)).resolve_left hb)
    ((w.total (by omega : a ≠ a+d)).resolve_left ha)

theorem stretch (w : Tier R L H) (hd : 0 < d) (he : d%4 ≠ 0)
    (hl : L ≤ a-56*d) (hu : a+59*d ≤ H) (hr : R a (a+d)) : R a (a+3*d) := by
  have hw := w.slice hd he hl hu
  simpa only [mul_zero,add_zero,mul_comm d 3] using
    end_dilation (hw.band 56 (by decide) (by decide)) (by simpa using hr)

theorem stretch_left (w : Tier R L H) (hd : 0 < d) (he : d%4 ≠ 0)
    (hl : L ≤ a-58*d) (hu : a+57*d ≤ H) (hr : R a (a+d)) : R (a-2*d) (a+d) := by
  have hh := w.dual.stretch (a := -(a+d)) hd he (by omega) (by omega) (by simpa using hr)
  change R (-(-(a+d)+3*d)) (-(-(a+d))) at hh
  rwa [show -(-(a+d)+3*d) = a-2*d by omega, neg_neg] at hh

theorem push_three (w : Tier R L H) (hd : 0 < d) (he : d%4 ≠ 0)
    (hl : L ≤ a-64*d) (hu : a+64*d ≤ H) (hj : Jump R a d) : Jump R a (3*d) := by
  refine ⟨w.stretch hd he (by omega) (by omega) hj.1,?_⟩
  have hh := w.either (a := a+2*d) (by omega) hd he (by omega)
  rw [show a+2*d+d = a+3*d by omega] at hh
  have hf := hh.resolve_left (w.rising a d (by omega) hd (by omega) (by omega) hj.1 hj.2)
  rw [show a+2*d+2*d = a+3*d+d by omega] at hf
  simpa only [show a+3*d+3*d = a+2*(3*d) by omega] using
    w.stretch hd he (by omega) (by omega) hf

theorem middle_three (w : Tier R L H) (hd : 0 < d) (he : d%4 ≠ 0)
    (hl : L ≤ a-64*d) (hu : a+64*d ≤ H) (hj : Jump R a d) :
    Jump R (a-2*d) (3*d) := by
  have h₁ := w.stretch_left hd he (by omega) (by omega) hj.1
  have h₂ := w.stretch (a := a+d) hd he (by omega) (by omega)
    (by rw [show a+d+d = a+2*d by omega]; exact hj.2)
  unfold Jump
  rw [show a-2*d+3*d = a+d by omega, show a-2*d+2*(3*d) = a+d+3*d by omega]
  exact ⟨h₁,h₂⟩

end Tier

theorem Window.tier {R : RelationZ} {L H : ℤ} (w : Window R L H) : Tier R L H :=
  ⟨w.toLine,fun a d ha hd _ => w.falling a d ha hd,
    fun a d ha hd _ => w.rising a d ha hd⟩
end Direction
end Erdos195
