import Erdos195.FibreAnalysis
import Erdos195.Spectrum

/-!
# Avoid arbitrary finite displacement fibres at every centre and depth

All quantifiers over signed steps include both directions. The assertion
that each fibre is finite is only pointwise: no common bound, growth
rate or computability assumption is needed.
-/

namespace Erdos195

open Island Ray

namespace Fibre

variable {h : Bool} {g : Gauge} {e : Preference} {T : ℕ} {u : ℤ → ℕ} {a b : ℤ} {k : ℕ}

theorem Trace.symmetric (q : Trace false g e T u a b k) :
    2*b.natAbs + g k b.natAbs < a.natAbs ∧
    3*b.natAbs + g k b.natAbs < (b-a).natAbs ∧
    4*b.natAbs + g k b.natAbs < (2*b-a).natAbs ∧
    7*b.natAbs + 2*g k b.natAbs < (3*b-2*a).natAbs ∧
    ((a < 0 ∧ 0 < 2*b-a ∧ 2*b-a < 3*b-2*a) ∨
      (0 < a ∧ 2*b-a < 0 ∧ 3*b-2*a < 2*b-a)) := by
  have hh := q.escapes
  simp only [view,Bool.false_eq_true,↓reduceIte] at hh
  omega

theorem Trace.biased (q : Trace true g e T u a b k) :
    a < -(T:ℤ) ∧ (2*(b.toNat:ℤ) + g k b.toNat) < -a ∧
    3*(b.toNat:ℤ) + g k b.toNat < b-a ∧
    4*(b.toNat:ℤ) + g k b.toNat < 2*b-a ∧ 2*b-a < 3*b-2*a := by
  have hh := q.escapes
  have := q.large.1
  simp only [view,↓reduceIte] at hh
  omega

structure Certificate (h : Bool) (g : Gauge) (e : Preference) (T : ℕ)
    (f : ℕ ≃ ℤ) (u : ℤ → ℕ) : Prop where
  starts : f 0 = 0
  trace : ∀ a b, Four f a b → ∀ k, Split k a b → Trace h g e T u a b k

theorem Certificate.no_five {f : ℕ ≃ ℤ} (q : Certificate h g e T f u)
    (m : ℕ) (hm : 5 ≤ m) : ¬ HasMonotoneAP f m := by
  rintro ⟨l,hap,hp⟩
  obtain ⟨hl, x, d, he⟩ := signed_ap hap
  rw [List.length_map] at hl
  have ho (i j : ℕ) (hij : i < j) (hj : j ≤ 4) :
      f.symm (x+i*d) < f.symm (x+j*d) := by
    rw [← he i (by simp; omega), ← he j (by simp; omega), List.getElem_map, List.getElem_map,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact List.pairwise_iff_getElem.mp hp i j (by omega) (by omega) hij
  have h₁ := ho 0 1 (by decide) (by decide)
  have h₂ := ho 1 2 (by decide) (by decide)
  have h₃ := ho 2 3 (by decide) (by decide)
  have h₄ := ho 3 4 (by decide) (by decide)
  norm_num at h₁ h₂ h₃ h₄
  obtain ⟨j,s⟩ := split_exists (show x ≠ x+d from fun he =>
    (ne_of_lt h₁) (congrArg f.symm he))
  have hs := s.third.symm
  have t := (q.trace x (x+d) (by
    unfold Four
    rw [show 2*(x+d)-x = x+2*d by omega,show 3*(x+d)-2*x = x+3*d by omega]
    exact ⟨h₁,h₂,h₃⟩) j s).next
  rw [show 2*(x+d)-x = x+2*d by omega] at t hs
  have t' := (q.trace (x+d) (x+2*d) (by
    unfold Four
    rw [show 2*(x+2*d)-(x+d) = x+3*d by omega,show 3*(x+2*d)-2*(x+d) = x+4*d by omega]
    exact ⟨h₂,h₃,h₄⟩) j hs).first
  omega

theorem certificate (h : Bool) (g : Gauge) (he : Fading e) (T : ℕ) :
    ∃ (f : ℕ ≃ ℤ) (u : ℤ → ℕ), Certificate h g e T f u := by
  obtain ⟨p⟩ := chain_exists h g he T
  obtain ⟨f,hf⟩ := p.deck.enumerate
  exact ⟨f,p.stage,p.first_zero hf,fun _ _ hp _ s =>
    p.trace s (hf _ _ hp.1) (hf _ _ hp.2.1) (hf _ _ hp.2.2)⟩

end Fibre

open Fibre

/-- Forbidden *signed displacements* can be chosen independently at
each middle point b and dyadic depth k. A prescribed central interval
is simultaneously excluded from all four roles. -/
theorem prescribed_fibres (T : ℕ) (D : ℕ → ℤ → Set ℤ)
    (fin : ∀ k b, (D k b).Finite) :
    ∃ f : ℕ ≃ ℤ, f 0 = 0 ∧ (∀ m : ℕ, 5 ≤ m → ¬ HasMonotoneAP f m) ∧
      ∀ a b, Four f a b → ∀ k, Split k a b →
        b-a ∉ D k b ∧ key zig a k = false ∧ key zig a (k+1) = false ∧
        T < a.natAbs ∧ T < b.natAbs ∧ T < (2*b-a).natAbs ∧ T < (3*b-2*a).natAbs := by
  choose B hB using fun k b => finite_bound (fin k b)
  let g : Gauge := fun k r => B k r + B k (-(r:ℤ))
  obtain ⟨f,u,q⟩ := certificate false g zig_fading T
  refine ⟨f,q.starts,q.no_five,?_⟩
  intro a b hp k s
  have h := q.trace _ _ hp k s
  refine ⟨?_,h.fast,h.extra rfl,h.large⟩
  intro hd
  have hb := hB k b _ hd
  have ht := h.symmetric.2.1
  unfold g at ht
  rcases le_or_gt 0 b with hn | hn
  · rw [Int.natAbs_of_nonneg hn] at ht
    omega
  · rw [show (b.natAbs:ℤ) = -b by omega,neg_neg] at ht
    omega

/-- The directional version protects the whole half-line, in addition
to excluding arbitrarily many odd factors independently at every depth. -/
theorem half_fibres (T : ℕ) (Q : ℕ → ℕ) :
    ∃ f : ℕ ≃ ℤ, f 0 = 0 ∧ (∀ m : ℕ, 5 ≤ m → ¬ HasMonotoneAP f m) ∧
      ∀ a b, Four f a b → a < -(T:ℤ) ∧ 0 < 2*b-a ∧ 2*b-a < 3*b-2*a ∧
        ∀ (k : ℕ) (q : ℤ), q % 2 = 1 → b-a = 2^k*q → (Q k:ℤ) < q := by
  let g : Gauge := fun k _ => 2^k*Q k
  obtain ⟨f,u,H⟩ := certificate true g zig_fading T
  refine ⟨f,H.starts,H.no_five,?_⟩
  intro a b hp
  obtain ⟨j,s⟩ := split_exists (show a ≠ b from fun he => (ne_of_lt hp.1) (congrArg f.symm he))
  obtain ⟨ha,_,_,hc,hd⟩ := (H.trace a b hp j s).biased
  refine ⟨ha,by omega,hd,?_⟩
  intro k q hq he
  have hh := (H.trace a b hp k (Split.signed_iff.mpr ⟨q,hq,he⟩)).biased.2.2.1
  unfold g at hh
  push_cast at hh
  exact lt_of_mul_lt_mul_left (show (2:ℤ)^k*Q k < 2^k*q by omega) (by positivity)

end Erdos195
