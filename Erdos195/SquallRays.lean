import Erdos195.SquallQuarter
import Erdos195.SurgeRay

/-! # Outward conclusions at simultaneous scales on every ray -/

namespace Erdos195.Squall
open Filter Erdos195.Span

/-- All conclusions of a single pulse hold at the same octave.
Full limiting coverage is over all octaves, not just this subset. -/
structure Law (p : Ranking) : Prop where
  columns : ∀ {d B E}, Budget d B → Follows d → Waste d E →
    ∀ J, Tendsto (fun i => density (Met p d B E J i) (d i)) atTop (nhds 1)
  octaves : ∀ F : ℕ → ℝ, (∀ i, 0 < F i) → Summable (fun i => 1/F i) →
    ∀ J N C r : ℕ, ∃ k ≥ J, ∃ b : ℕ, (2:ℝ)^b < F k ∧ 2^b < k^2 ∧ C*(2^b)^r < 2^k ∧
      (∀ i : ℕ, 2^k ≤ i → N ≤ p i) ∧ Far p (2^k) ∧ Pulse p (2^k) (2^b) ∧
      Quarter p (2^k) (breadth k) (side k)

variable {p : Ranking} {r d : ℤ}

theorem far_tail (h : Surge.TailFree p) : ∀ᶠ k : ℕ in atTop, Far p (2^k) := by
  obtain ⟨J,c⟩ := eventually_atTop.mp (protected_tail h)
  refine eventually_atTop.mpr ⟨J+1,?_⟩
  rintro (_|k) hk
  · omega
  unfold Far
  rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  exact c k (by omega)

theorem squall (hp : Function.Injective p) (h4 : Surge.TailFree p) : Law p := by
  refine ⟨fun {_ _ _} a b e => full hp h4 a b e,?_⟩
  intro F hf hs J N C r
  obtain ⟨I,hi⟩ := eventually_atTop.mp ((far_tail h4).and eventual_shape)
  obtain ⟨k,hk,b,ha,hb,hc,late,_,ht⟩ := select hp h4 hf hs (J+I) N C r
  obtain ⟨g,f⟩ := hi k (by omega)
  exact ⟨k,by omega,b,ha,hb,hc,late,g,ht,ht.quarter hp g (f _ (by positivity) hb)⟩

theorem quarter (hp : Function.Injective p) (h4 : Surge.TailFree p) (J N : ℕ) :
    ∃ k ≥ J, (∀ i : ℕ, 2^k ≤ i → N ≤ p i) ∧
      Quarter p (2^k) (breadth k) (side k) := by
  have hh := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  have ss := (summable_nat_add_iff 1).mpr hh
  obtain ⟨k,hk,_,_,_,_,hl,_,_,hq⟩ := (squall hp h4).octaves
    (fun i => (↑(i+1:ℕ):ℝ)^2) (fun i => by positivity) ss J N 1 1
  exact ⟨k,hk,hl,hq⟩

theorem lattice (hp : Function.Injective p) (h4 : FourFree p) (r : ℤ) (hd : d ≠ 0) :
    Law (fun x => p (r+d*x)) :=
  squall (affine_inj hp r hd) (Surge.global_tail (affine_fourFree h4 r d))

theorem permutation (f : ℕ ≃ ℤ) :
    HasMonotoneAP f 4 ∨ ∀ r d : ℤ, d ≠ 0 → Law (fun x => f.symm (r+d*x)) :=
  or_iff_not_imp_left.mpr fun h4 r _ => lattice f.symm.injective ((fourFree_iff f).mpr h4) r

theorem ray {A : RayMerge.Ray} (ha : Function.Injective A) (ca : RayMerge.Clean A) :
    Law (Surge.clock A) := squall (Surge.clock_inj ha) (Surge.clock_free ca)

theorem progression {A : RayMerge.Ray} (ha : Function.Injective A) (ca : RayMerge.Clean A)
    (u : ℕ) {D : ℕ} (hd : 0 < D) : Law (Surge.clock fun i => A (u+D*i)) := by
  apply ray
  · intro x y he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel (ha he))
  intro a b c e ha₀ ha₁
  apply ca
  · linarith [congrArg (D*·) ha₀]
  · linarith [congrArg (D*·) ha₁]

theorem clock_up {A : RayMerge.Ray} {x t : ℕ} :
    Up (Surge.clock A) x t ↔ A x < A (x+t) ∧ A (x+t) < A (x+2*t) := by
  simp only [Up, Surge.clock_eq]
  omega

end Erdos195.Squall
