import Erdos195.MantissaSpectrum

/-!
# Sharp two-ended conflicts between two concentric interval cuts

The two ends of each old pair are tested in both possible orders. The
middle continuations must lie in the new shell and the last continuations
outside it. This elementary obstruction fills an interval of step sizes.
-/

namespace Erdos195
namespace CutBand

open Mantissa

def At (p : Ranking) (n : ℕ) (r : ℤ) := ∀ x : ℤ, p x < n ↔ -r ≤ x ∧ x < r

def Clash (r s h : ℤ) : Prop :=
  ∃ x : ℤ, -r ≤ x ∧ x+h < r ∧ -s ≤ x-h ∧ x-h < -r ∧
    r ≤ x+2*h ∧ x+2*h < s ∧ x-2*h < -s ∧ s ≤ x+3*h

theorem clash_iff {r s h : ℤ} :
    Clash r s h ↔ h < 2*r ∧ 2*r < 3*h ∧ 3*h < 2*s ∧ 2*s < 5*h := by
  constructor
  · rintro ⟨x, hx⟩
    omega
  · intro hh
    exact ⟨(-h)/2, by omega⟩

variable {p : Ranking} {r s h : ℤ} {n m : ℕ}

theorem force (hi : Function.Injective p) (hr : At p n r) (hs : At p m s)
    (hc : Clash r s h) :
    ∃ x d : ℤ, (d = h ∨ d = -h) ∧ Walk p x d ∧ p (x+2*d) < m ∧ m ≤ p (x+3*d) := by
  obtain ⟨x, hx⟩ := hc
  have ha := (hr x).mpr (by omega)
  have hb := (hr (x+h)).mpr (by omega)
  have hu := hi.ne (show x ≠ x+h by omega)
  rcases lt_or_gt_of_ne hu with h₁ | h₁
  · have hl := mt (hr (x+2*h)).mp (by omega)
    have hm := (hs (x+2*h)).mpr (by omega)
    have hn := mt (hs (x+3*h)).mp (by omega)
    exact ⟨x, h, Or.inl rfl, ⟨h₁, by omega, by omega⟩, hm, by omega⟩
  · have hl := mt (hr (x+h+2*(-h))).mp (by omega)
    have hm := (hs (x+h+2*(-h))).mpr (by omega)
    have hn := mt (hs (x+h+3*(-h))).mp (by omega)
    refine ⟨x+h, -h, Or.inr rfl, ?_, hm, by omega⟩
    unfold Walk
    rw [show x+h+-h = x by omega]
    omega

theorem no_clash (hi : Function.Injective p) (hr : At p n r) (hs : At p m s)
    (hc : Closed p m) : ¬Clash r s h := by
  intro hh
  obtain ⟨x, d, _, ⟨ha, hb, hd⟩, hx, _⟩ := force hi hr hs hh
  have h₁ : 2*(x+d)-x = x+2*d := by omega
  have h₂ : 3*(x+d)-2*x = x+3*d := by omega
  have ht := hc x (x+d) ha (by rwa [h₁]) (by rwa [h₁])
  rw [h₁, h₂] at ht
  exact lt_asymm hd ht

/-- The last old point must be paid for all the way out to its extreme
continuation, even if the second cut only satisfies the finite test. -/
theorem price (hi : Function.Injective p) (hr : At p n r) (hs : At p m s)
    (hc : Closed p m) (hrs : r < s) {x : ℤ} (hx : -r ≤ x ∧ x < r)
    (hm : ∀ y : ℤ, -r ≤ y ∧ y < r → p y ≤ p x) :
    3*(mag x : ℤ) + 2*r < s := by
  have ha (c : ℤ) (ho : -s ≤ c ∧ c < s) (hn : ¬(-r ≤ c ∧ c < r))
      (hb : -r ≤ 2*x-c ∧ 2*x-c < r) : -s ≤ 2*c-x ∧ 2*c-x < s := by
    have h₁ := lt_of_le_of_ne (hm _ hb) (hi.ne (by omega))
    have h₂ := (hr x).mpr hx
    have h₃ := mt (hr c).mp hn
    have h₄ := (hs c).mpr ho
    have he : 2*x-(2*x-c) = c := by omega
    have ht := hc (2*x-c) x h₁ (by rw [he]; omega) (by rwa [he])
    rw [he, show 3*x-2*(2*x-c) = 2*c-x by omega] at ht
    exact (hs _).mp (ht.trans h₄)
  unfold mag
  split
  · have := ha (max (-s) (2*x-r+1)) (by omega) (by omega) (by omega)
    omega
  · have := ha (min (s-1) (2*x+r)) (by omega) (by omega) (by omega)
    omega

theorem separation (hi : Function.Injective p) (hr : At p n r) (hs : At p m s)
    (hc : Closed p m) (hr₀ : 0 < r) (hrs : r < s) : 5*r-2 ≤ s := by
  obtain ⟨x, hx, hm⟩ := Finset.exists_max_image (Finset.Ico (-r) r) p
    (Finset.nonempty_Ico.mpr (by omega))
  have hh := price hi hr hs hc hrs (Finset.mem_Ico.mp hx)
    (fun y hy => hm y (Finset.mem_Ico.mpr hy))
  by_contra! h
  apply no_clash (h := min (2*r-1) ((2*s-1)/3)) hi hr hs hc
  rw [clash_iff]
  omega

end CutBand

open CutBand Mantissa in
/-- Every realization of the exact cuts used in the mantissa construction
has a four with odd part 7 at every even valuation. -/
theorem forced_seven {p : Ranking} (hi : Function.Injective p) (hc : Cuts p) (n : ℕ) :
    ∃ x d : ℤ, d.natAbs = 7*4^n ∧ Walk p x d := by
  have ht (i : ℕ) : At p (2*4^i) (4^i) := hc i
  have hh : Clash (4^(n+1)) (4^(n+2)) (7*4^n) := by
    have hp : (0:ℤ) < 4^n := by positivity
    rw [clash_iff, pow_add _ n 2, pow_succ]
    omega
  obtain ⟨x, d, hd, hw, _⟩ := force hi (ht _) (ht _) hh
  refine ⟨x, d, ?_, hw⟩
  have hp : (0:ℤ) < 4^n := by positivity
  have he : (d.natAbs:ℤ) = 7*4^n := by omega
  exact_mod_cast he

end Erdos195
