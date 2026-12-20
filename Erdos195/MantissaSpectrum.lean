import Erdos195.MantissaLocal
import Erdos195.MantissaWitness

/-!
# Exact signed step spectrum with linear growth in both directions

The dyadic orbits of 1 and 3 are excluded simultaneously. Every other
nonzero signed step occurs, and all its occurrences are localized.
-/

namespace Erdos195
namespace Mantissa

def Walk (p : Ranking) (x h : ℤ) : Prop :=
  p x < p (x+h) ∧ p (x+h) < p (x+2*h) ∧ p (x+2*h) < p (x+3*h)

def Cuts (p : Ranking) : Prop :=
  ∀ n : ℕ, ∀ x : ℤ, p x < 2*4^n ↔ -(4^n) ≤ x ∧ x < 4^n

theorem Cuts.rates {p : Ranking} (h : Cuts p) (hz : p 0 = 0) (hi : Function.Injective p) (x : ℤ) :
    x.natAbs ≤ 2*p x ∧ p x ≤ 8*x.natAbs := by
  by_cases hx : x = 0
  · subst x; simp [hz]
  have cut (n : ℕ) : p x < 2*4^n ↔ mag x < 4^n := by
    rw [h, mag_lt]; push_cast; rfl
  by_cases hm : mag x = 0
  · have hh := (cut 0).mpr (by omega)
    rw [show x = -1 by unfold mag at hm; split at hm <;> omega] at hh ⊢
    have := hi.ne (show (-1:ℤ) ≠ 0 by decide)
    omega
  let n := Nat.log 4 (mag x)
  have hl : 4^n ≤ mag x := Nat.pow_log_le_self _ hm
  have hu : mag x < 4^(n+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hs := (cut (n+1)).mpr hu
  have ht := mt (cut n).mp (not_lt.mpr hl)
  have hb := mag_bounds x
  rw [pow_succ] at hu hs
  omega

private theorem walk_bounds {p : Ranking}
    (hf : ∀ x y, p x < p y ↔ orderKey x < orderKey y)
    (x h : ℤ) (hw : Walk p x h) :
    x.natAbs ≤ 131*h.natAbs ∧ (x+3*h).natAbs ≤ 131*h.natAbs := by
  have hm := (hf _ _).mp hw.1
  have hn := (hf _ _).mp hw.2.1
  have ho := (hf _ _).mp hw.2.2
  rcases lt_trichotomy 0 h with hp | hp | hp
  · have hy : ¬ (128*h ≤ x ∨ x+3*h < -(128*h)) :=
      fun hy => (localized hp _ _ _ _ rfl (by omega) (by omega) hy).1 ⟨hm, hn, ho⟩
    omega
  · subst h; simp at hm
  · have hy : ¬ (128*(-h) ≤ x+3*h ∨ x < -(128*(-h))) :=
      fun hy => (localized (neg_pos.mpr hp) _ _ _ _ (by omega) (by omega) (by omega) hy).2
        ⟨hm, hn, ho⟩
    omega

private theorem walk_spectrum {p : Ranking}
    (hf : ∀ x y, p x < p y ↔ orderKey x < orderKey y) (h : ℤ) :
    (∃ x, Walk p x h) ↔
      h ≠ 0 ∧ ∀ k : ℕ, h.natAbs ≠ 2^k ∧ h.natAbs ≠ 3*2^k := by
  constructor
  · rintro ⟨x, hw⟩
    have hm := (hf _ _).mp hw.1
    have hn := (hf _ _).mp hw.2.1
    have ho := (hf _ _).mp hw.2.2
    have hh : h ≠ 0 := by intro he; subst h; simp at hm
    refine ⟨hh, fun k => ?_⟩
    have hs (q : ℤ) (hq : q = 1 ∨ q = 3) : (h.natAbs:ℤ) ≠ step q k := by
      intro he
      rcases lt_or_gt_of_ne hh with hp | hp
      · exact (ap_bend hq k (x+3*h) (x+2*h) (x+h) x (by omega) (by omega)
          (by omega)).2 ⟨hm, hn, ho⟩
      · exact (ap_bend hq k x (x+h) (x+2*h) (x+3*h) (by omega) (by omega)
          (by omega)).1 ⟨hm, hn, ho⟩
    have hu := hs 1 (by decide)
    have hv := hs 3 (by decide)
    simp only [step, one_mul] at hu hv
    constructor
    · exact fun he => hu (by rw [he]; push_cast; rfl)
    · exact fun he => hv (by rw [he]; push_cast; rfl)
  · rintro ⟨hh, hk⟩
    have ha : Allowed h.natAbs := by
      intro k
      obtain ⟨hu, hv⟩ := hk k
      exact ⟨by exact_mod_cast hu, by exact_mod_cast hv⟩
    obtain ⟨x, ht⟩ := twin (by omega : (0:ℤ) < h.natAbs) ha
    rcases lt_or_gt_of_ne hh with hp | hp
    · rw [show (h.natAbs:ℤ) = -h by omega] at ht
      refine ⟨-1-x, ?_⟩
      unfold Walk
      simp only [hf]
      rw [show -1-x+h = -1-(x+-h) by omega, show -1-x+2*h = -1-(x+2*(-h)) by omega,
        show -1-x+3*h = -1-(x+3*(-h)) by omega]
      exact ⟨ht.1.2, ht.2.1.2, ht.2.2.2⟩
    · rw [show (h.natAbs:ℤ) = h by omega] at ht
      exact ⟨x, (hf _ _).mpr ht.1.1, (hf _ _).mpr ht.2.1.1, (hf _ _).mpr ht.2.2.1⟩

end Mantissa

open Mantissa in
theorem mantissa_spectrum :
    ∃ f : ℕ ≃ ℤ, f 0 = 0 ∧ Cuts f.symm ∧
      (∀ x : ℤ, x.natAbs ≤ 2*f.symm x ∧ f.symm x ≤ 8*x.natAbs) ∧
      (∀ h : ℤ, (∃ x, Walk f.symm x h) ↔
        h ≠ 0 ∧ ∀ k : ℕ, h.natAbs ≠ 2^k ∧ h.natAbs ≠ 3*2^k) ∧
      ∀ x h : ℤ, Walk f.symm x h →
        x.natAbs ≤ 131*h.natAbs ∧ (x+3*h).natAbs ≤ 131*h.natAbs := by
  obtain ⟨f, hf⟩ := enumerate_key orderKey key_inj finite_lower
  have hh (x y : ℤ) : f.symm x < f.symm y ↔ orderKey x < orderKey y := by
    constructor
    · exact fun h => by simpa using hf h
    · intro h
      rcases lt_trichotomy (f.symm x) (f.symm y) with h' | h' | h'
      · exact h'
      · exact False.elim (h.ne (congrArg orderKey (f.symm.injective h')))
      · exact False.elim (lt_asymm h (by simpa using hf h'))
  have hc : Cuts f.symm := by
    intro n x
    rw [exact_cut hf, mag_lt]; push_cast; rfl
  have he : f 0 = 0 := by
    have hl := (hc 0 (f 0)).mp (by simp)
    by_contra hn
    have hy : f 0 = -1 := by omega
    have hs : orderKey 0 < orderKey (-1) := raw_lt (by decide +kernel)
    rw [← hy] at hs
    have hu := (hh _ _).mpr hs
    simp at hu
  have hz : f.symm 0 = 0 := by simpa only [he] using f.symm_apply_apply 0
  exact ⟨f, he, hc, hc.rates hz f.symm.injective, walk_spectrum hh, walk_bounds hh⟩

end Erdos195
