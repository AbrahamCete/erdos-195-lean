import Erdos195.RillWidth
import Erdos195.SpanQuiet

/-! # Purchasing the returning tree on each ray -/

namespace Erdos195.Rill
open Flare Branch Surge Tide

variable {p : Ranking} {K j : ℕ} {a : ℕ → ℕ} {X A L r x : ℤ}

private theorem fund (s : Setup K)
    (hp : Function.Injective p) (h4 : FourFree p) (hk : 0 < K)
    (he : X = 2^j*x+r) (hx : 1 ≤ X) (ha : 1 ≤ A)
    (hc : (s.factor*A*2^j)^(4*K) ≤ X)
    (hf : ∀ z t : ℤ, X ≤ 2*z → 0 < t → 2^j ∣ t → Limited t (price s.Z) →
      Narrow K z (A*t) → ¬ Desc p z t) :
    ∃ (D : ℤ) (n : ℕ), 6*X ≤ 2^j*D ∧ Access (zoom p j r) (x-100) n D := by
  have hb : (1:ℤ) ≤ 2^j := one_le_pow₀ (by decide)
  obtain ⟨n,hn,hs,hh⟩ := s.bill hx ha hb hc
  let M := (s.Q:ℤ)^n
  have hm : 1 ≤ M := one_le_pow₀ (by have := s.pl.big;omega)
  have hz := s.cost
  have hw : 2*(2^j*(100+price s.Z*M)) ≤ X := by
    have := le_mul_of_one_le_left (by positivity : 0 ≤ (2:ℤ)^j*(100+price s.Z*M)) ha
    exact (by omega : 2*(2^j*(100+price s.Z*M)) ≤
      2*(A*(2^j*(100+price s.Z*M)))).trans (hh.bound hk hx)
  suffices w : Well (zoom p j r) (x-100) s.Z M from
    ⟨_,0,hs.trans (le_mul_of_one_le_left (by positivity) hb),w.access s.pl hn le_rfl⟩
  refine ⟨zoom_inj hp _ _,affine_free h4 _ _,s.big,hm,?_⟩
  intro b t hl ht hu hlim h
  let Z := 2^j*b+r
  have hu' : X ≤ 2*Z := by
    have := mul_le_mul_of_nonneg_left
      (show x-(100+price s.Z*M) ≤ b by omega) (by omega : (0:ℤ) ≤ 2^j)
    rw [mul_sub] at this
    unfold Z;omega
  apply hf Z (2^j*t) hu' (by positivity) (dvd_mul_right _ _)
  · obtain ⟨z,k,hz,hz',eq⟩ := hlim
    exact ⟨z,j+k,hz,hz',by rw [eq,pow_add];ring⟩
  · apply (hh.half hk (by omega) hu').weaken (by positivity) _ (by omega) le_rfl
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (show t ≤
      100+price s.Z*M by omega) (by omega)) (by omega)
  · unfold Desc Erdos195.zoom at h
    simpa only [Desc,Z,show 2^j*(b+2*t)+r=2^j*b+r+2*(2^j*t) by ring,
      show 2^j*(b+t)+r=2^j*b+r+2^j*t by ring] using h

private def Dry (p : Ranking) (s : Setup K) (L : ℤ) (a : ℕ → ℕ) :=
  ∀ (j : ℕ) (z t : ℤ), 0 < z*t → 2^j ∣ t → Limited |t| (price s.Z) →
    Narrow K |z| (L*2^(a j)*|t|) → ¬ Desc p z t

variable {s : Setup K}

private theorem Dry.rev (h : Dry p s L a) : Dry (Beacon.rev p) s L a := by
  intro j z t he hd hl hc hr
  apply h j (-z) (-t) (by rwa [neg_mul_neg]) (dvd_neg.mpr hd) (by rwa [abs_neg])
    (by rwa [abs_neg,abs_neg])
  simpa only [Desc,Beacon.rev,neg_add,mul_neg] using hr

private theorem Dry.ample (h : Dry p s L a)
    (hp : Function.Injective p) (h4 : FourFree p) (hk : 0 < K)
    (ha : Cheap a) (hL : 1 ≤ L) : Ample p (account K (s.factor*L) ha) := by
  intro j r x hx
  have hp' := s.pos
  have hc := (charge (K := K) ha (one_le_mul_of_one_le_of_one_le hp' hL) j).trans hx
  rw [mul_assoc s.factor L] at hc
  have h₀ : 0 < 2^j*x+r := lt_of_lt_of_le (by positivity) hc
  have h₁ : 0 < L*2^(a j) := by positivity
  apply fund s hp h4 hk rfl (by omega) h₁ hc
  intro z t hz ht hd hl hs
  exact h j z t (mul_pos (by omega) ht) hd (by rwa [abs_of_pos ht])
    (by rwa [abs_of_pos (by omega : 0 < z),abs_of_pos ht])

/-- No multiplier or summable tariff can eliminate the alphabet. -/
theorem raw (s : Setup K) (hp : Function.Injective p) (h4 : FourFree p) (hk : 0 < K)
    (ha : Cheap a) (hL : 1 ≤ L) :
    ∃ (j : ℕ) (z t : ℤ), 0 < z*t ∧ 2^j ∣ t ∧ Limited |t| (price s.Z) ∧
      Narrow K |z| (L*2^(a j)*|t|) ∧ Desc p z t := by
  have hn : ¬ Dry p s L a := by
    intro h
    have := s.pos
    exact breakdown hp h4 (show 10^26 ≤ (account K (s.factor*L) ha).scale from
      le_add_of_nonneg_right (by positivity)) (h.ample hp h4 hk ha hL)
      (h.rev.ample (Beacon.rev_inj hp) (reverse_free h4) hk ha hL)
  unfold Dry at hn
  push Not at hn
  exact hn

end Erdos195.Rill
