import Erdos195.LaneGate
import Erdos195.LaneCertificate

/-!
# A uniform obstruction on successive scales

Tripling keeps the initial endpoint fixed. Thus a single odd dilation
works on an arbitrary number of successive dyadic levels, even if the
original settling thresholds had no common bound.
-/

namespace Erdos195.Lane

open Escape Direction Inward

abbrev mesh : ℤ := 3^33
def coarse (p : Ranking) (x : ℤ) := p (mesh*x)

variable {p : Ranking} {x : ℤ}

private theorem Anchor.stretch (h : Anchor p) (hs : Phase p 0) (k : ℕ)
    (hk : k ≤ 33) (hx : 10^17+4 ≤ x) (hb : 29*3^k ≤ x) (he : x%2 = 0) :
    p x < p (x+3^k) := by
  induction k with
  | zero => simpa using h.unit hs hx he
  | succ k ih =>
    let d : ℤ := 3^k
    have hd : 0 < d := by unfold d; positivity
    have hu := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) (show k ≤ 32 by omega)
    rw [pow_succ] at hb
    change 29*(d*3) ≤ x at hb
    have hlimit : 58*d ≤ 2^59 := by
      exact (mul_le_mul_of_nonneg_left hu (by decide : (0:ℤ) ≤ 58)).trans (by decide)
    have w : Window (R p) (x-56*d) (x+59*d) := by
      refine ⟨line h.inj,?_,?_⟩
      · intro a t ha ht ha'
        exact h.still _ _ (by omega) ht (by omega)
          ⟨0,t,by rw [abs_of_pos ht]; omega,by simp⟩
      · intro a t ha ht _
        exact h.up _ _ (by omega) ht
    rw [pow_succ']
    exact w.stretch hd le_rfl le_rfl (ih (by omega) (by change 29*d ≤ x; omega))

theorem Anchor.right (h : Anchor p) (hs : Phase p 0) (hx : 30 ≤ x) (he : x%2 = 0) :
    coarse p x < coarse p (x+1) := by
  have hh := mul_le_mul_of_nonneg_left hx (by decide : (0:ℤ) ≤ mesh)
  unfold coarse
  rw [mul_add,mul_one]
  exact h.stretch hs 33 le_rfl (by unfold mesh at *; omega)
    (by unfold mesh at *; omega) (by rw [Int.mul_emod,he]; simp)

theorem Anchor.orient (h : Anchor p) (hs : Phase p 0)
    {x y : ℤ} (he : FirstBit x y) : coarse p x < coarse p y := by
  obtain ⟨he,hx,hy,rfl|rfl⟩ := he
  · exact h.right hs hx he
  have h₁ := h.right hs (show 30 ≤ x-2 by omega) (by omega)
  have h₂ := h.right hs hx he
  have hm : 0 < mesh := by decide
  refine (lt_or_gt_of_ne (h.inj.ne (show mesh*x ≠ mesh*(x-1) by
    exact fun e => by have := mul_left_cancel₀ hm.ne' e; omega))).resolve_right ?_
  intro hn
  have hh := h.up (mesh*(x-2)) mesh (by have := mul_nonneg hm.le (show 0 ≤ x-2 by omega); omega) hm
  rw [show mesh*(x-2)+mesh = mesh*(x-2+1) by ring,
      show mesh*(x-2)+2*mesh = mesh*x by ring,
      show mesh*(x-2)+3*mesh = mesh*(x+1) by ring] at hh
  rw [show x-2+1 = x-1 by omega] at hh h₁
  exact hh h₁ hn h₂

theorem Anchor.second (h : Anchor p) (hs : Phase (zoom p 1 0) 0)
    {x y : ℤ} (he : SecondBit x y) : coarse p x < coarse p y := by
  unfold SecondBit at he
  have hh := (h.lift 1).orient hs (show FirstBit (x/2) (y/2) by unfold FirstBit; omega)
  unfold coarse zoom at *
  rw [pow_one,add_zero,add_zero,show 2*(mesh*(x/2)) = mesh*x by
        rw [mul_left_comm]; congr 1; omega,show 2*(mesh*(y/2)) = mesh*y by
        rw [mul_left_comm]; congr 1; omega] at hh
  exact hh

theorem Anchor.block (h : Anchor p) (hs : Phase p 0) (ht : Phase (zoom p 1 0) 0)
    {b : ℤ} (hb : 15 ≤ b) (ho : b%2 = 1)
    (hf : ∀ i : ℤ, i ≠ b → Roster i → coarse p b < coarse p i) : False := by
  have hu : b ≤ 29 := by
    by_contra! hbig
    obtain ⟨y,hy,hr⟩ : ∃ y : ℤ, FirstBit y b ∧ Roster y := by
      unfold FirstBit Roster
      by_cases h : b%4 = 1
      · exact ⟨b+1,by omega⟩
      exact ⟨b-1,by omega⟩
    exact not_lt_of_gt (h.orient hs hy) (hf y (by unfold FirstBit at hy; omega) hr)
  have hm : 0 < mesh := by decide
  have hi : Function.Injective (coarse p) := fun _ _ he => mul_left_cancel₀ hm.ne' (h.inj he)
  apply impossible
  refine ⟨R (coarse p),line hi,b,⟨hb,hu,ho⟩,hf,?_,?_,?_⟩
  · intro a c he
    rcases he with ⟨rfl,hc⟩|he|he
    · simpa only [R,coarse,mul_zero] using h.first (mesh*c) (by positivity)
    · exact h.orient hs he
    · exact h.second ht he
  · intro a t ht ha hb he
    have hs := mul_le_mul_of_nonneg_left he hm.le
    have h₀ := mul_pos hm (show 0 < a by omega)
    have hm' := h.still (mesh*a) (mesh*t) (by omega) (mul_pos hm ht)
    rw [show mesh*(a+2*t) = mesh*a+2*(mesh*t) by ring,
        show mesh*(5*a) = 5*(mesh*a) by ring] at hs
    simp only [R,coarse]
    rw [show mesh*(a+2*t) = mesh*a+2*(mesh*t) by ring,mul_add]
    refine hm' hs ⟨0,mesh*t,?_,by simp⟩
    rw [abs_of_pos (mul_pos hm ht)]
    exact (mul_le_mul_of_nonneg_left (show t ≤ 54 by omega) hm.le).trans (by decide)
  · intro a t ht ha _
    simp only [R,coarse]
    rw [show mesh*(a+3*t) = mesh*a+3*(mesh*t) by ring,
        show mesh*(a+2*t) = mesh*a+2*(mesh*t) by ring,mul_add]
    exact h.up _ _ (mul_nonneg hm.le ha) (mul_pos hm ht)

end Erdos195.Lane
