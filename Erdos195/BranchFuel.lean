import Erdos195.BranchNet

/-! # Allowing an exceptional set of dyadic cells in the returning tree -/

namespace Erdos195.Branch
open Beacon Chord Surge

structure Budget where
  scale : ℤ
  rate : ℕ → ℕ
  mono : Monotone rate
  cheap : Cheap rate

def fee (M : Budget) (k : ℕ) : ℤ := M.scale * (2^k + 2^(M.rate k))

/-- The excluded return trip is measured in physical coordinates on
either ray, not in the local coordinates of a changing grid. -/
def Deny (p : Ranking) (M : Budget) : Prop :=
  ∀ (j : ℕ) (x t : ℤ), fee M j ≤ 2*|x| → 0 < x*t → 2^j ∣ t →
    t*t ≤ 10^21 * 2^j * |x| → ¬ Tide.Desc p x t

/-- A supply of short comparisons at every paid resolution. The cap
`D` on the tested gaps may exceed the square of the local test scale. -/
def Ample (p : Ranking) (M : Budget) : Prop :=
  ∀ (k : ℕ) (r x : ℤ), fee M k ≤ 2^k*x+r →
    ∃ (D : ℤ) (n : ℕ), 6*(2^k*x+r) ≤ 2^k*D ∧ Flare.Access (zoom p k r) (x-100) n D

variable {M : Budget} {k i : ℕ}

theorem fee_mono (hm : 0 ≤ M.scale) (hi : i ≤ k) : fee M i ≤ fee M k := by
  apply mul_le_mul_of_nonneg_left _ hm
  exact add_le_add (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hi)
    (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (M.mono hi))

theorem Deny.rev {p : Ranking} (h : Deny p M) : Deny (Beacon.rev p) M := by
  intro j x t hx he hd hc hr
  apply h j (-x) (-t) (by rwa [abs_neg]) (by rwa [neg_mul_neg]) (dvd_neg.mpr hd)
    (by rwa [neg_mul_neg,abs_neg])
  simpa only [Tide.Desc,Beacon.rev,neg_add,mul_neg] using hr

/-- A single launch needs at most 32 bits of low representatives.
They may be chosen separately for each distant centre. -/
def Jet (p : Ranking) (j : ℤ) := ∃ T : ℤ, 1 ≤ T ∧ ∀ b : ℤ, T ≤ b → b%2 ≠ j →
  ∀ a : ℤ, a%2=j → ∃ z : ℤ, z ≤ T ∧ (2:ℤ)^32 ∣ z-a ∧ p (2*b-z) < p b

structure Ready (p : Ranking) : Prop where
  phase : ∃ j, Phase p j
  opposed : ∀ {j}, Phase p j → Phase (rev p) (1-j)
  jet : ∀ {j}, Phase p j → Jet p j

theorem ready {p : Ranking} (h : Compass p) : Ready p := by
  refine ⟨h.phase,?_,?_⟩
  · intro j hj
    obtain ⟨l,hl⟩ := h.rev.phase
    have he : l ≠ j := by rintro rfl;exact h.opposed hj hl
    have := hl.bit
    have := hj.bit
    rwa [show 1-j=l by omega]
  intro j hj
  let S := Finset.Icc (0:ℤ) (2^32)
  obtain ⟨W,hW⟩ := prior h.inj (S.sup p+1)
  obtain ⟨R,_,hr⟩ := h.oriented hj
  refine ⟨max (max W R) (2^32),by norm_num,?_⟩
  intro b hb he a ha
  let z := a%2^32
  have hz : 0 ≤ z ∧ z < 2^32 :=
    ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  have hz' : z%2 = a%2 := by unfold z;norm_num
  have hl := Finset.le_sup (f := p) (show z ∈ S from Finset.mem_Icc.mpr ⟨hz.1,hz.2.le⟩)
  have hh : p z < p b := lt_of_le_of_lt hl (hW b (by omega))
  refine ⟨z,by omega,⟨-(a/2^32),by unfold z;rw [mul_neg];linarith [Int.emod_add_mul_ediv a (2^32)]⟩,
    (lt_or_gt_of_ne (h.inj.ne (show 2*b-z ≠ b by omega))).resolve_right fun hu => ?_⟩
  exact he (hr b (b-z) (by omega) (by omega) (.inr (.inl (by omega)))
    (by rw [show b-(b-z)=z by omega];exact hh) (by rwa [show b+(b-z)=2*b-z by omega]))

abbrev Weight := ℕ → ℤ → ℝ

def reverse (w : Weight) : Weight := fun k r => w k (-r)

/-- Local arguments only need a bound on each child separately. -/
def Weak (w : Weight) : Prop :=
  ∀ (k : ℕ) (r j : ℤ), w (k+1) (2^k*j+r) ≤ w k r

/-- Summing the disjoint branches needs a bound on the joint bill. -/
def Split (w : Weight) : Prop :=
  ∀ (k : ℕ) (r j : ℤ), w (k+1) (2^k*j+r)+w (k+1) (2^k*(1-j)+r) ≤ w k r

theorem Split.weak {w : Weight} (hs : Split w) (h : ∀ k r, 0 ≤ w k r) : Weak w :=
  fun k r j => (le_add_of_nonneg_right (h _ _)).trans (hs k r j)

structure Allowance (p : Ranking) (M : Budget) (w : Weight) (rule : Prop) : Prop where
  inj : Function.Injective p
  free : FourFree p
  nonneg : ∀ k r, 0 ≤ w k r
  bound : rule
  chart : ∀ k r, w k r * 2^k ≤ 1 → Ready (zoom p k r)
  serve : Deny p M ∨ ∀ (k : ℕ) (r x : ℤ), w k r * 2^k ≤ 1 → fee M k ≤ 2^k*x+r →
    ∃ (D : ℤ) (n : ℕ), 6*(2^k*x+r) ≤ 2^k*D ∧ Flare.Access (zoom p k r) (x-100) n D

abbrev Grant (p : Ranking) (M : Budget) (w : Weight) := Allowance p M w (Weak w)
abbrev Fuel (p : Ranking) (M : Budget) (w : Weight) := Allowance p M w (Split w)

theorem Fuel.grant {p : Ranking} {w : Weight} (h : Fuel p M w) : Grant p M w :=
  ⟨h.inj,h.free,h.nonneg,h.bound.weak h.nonneg,h.chart,h.serve⟩

theorem unrestricted {p : Ranking} (hp : Compass p) (h : Deny p M ∨ Ample p M) :
    Fuel p M (fun _ _ => 0) := by
  refine ⟨hp.inj,hp.free,fun _ _ => le_rfl,by simp [Split],fun k r _ => ready (subcompass hp k r),?_⟩
  exact h.imp_right fun e k r x _ => e k r x

end Erdos195.Branch
