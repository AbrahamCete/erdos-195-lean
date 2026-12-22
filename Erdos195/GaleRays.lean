import Erdos195.GalePowers

/-! # Straddling triples at every sufficiently late time, in every ray -/

namespace Erdos195.Gale
open Erdos195.Squall Filter

/-- All conclusions beyond the corrected density test apply at its
canonical octave, including the independent outward matching there. -/
structure Scene (p : Ranking) (F : ℕ → ℝ) (T : ℕ) (α ε : ℝ)
    (J N C r k b : ℕ) : Prop where
  height : J ≤ k
  outer : Last p F T α k
  error : ∀ i ≥ k, drift F i < ε
  price : (2:ℝ)^b < F k
  small : 2^b < k^2
  margin : C*(2^b)^r < 2^k
  late : ∀ i : ℕ, 2^k ≤ i → N ≤ p i
  safe : Span.Protected p (↑(2^k:ℕ))
  dip : Dip p T (2^k) (2^b)
  rich : Rich p (2^k) T k (depth k)
  short : Short p (2^k) T k
  outward : Quarter p (2^k) (breadth k) (side k)

/-- Prices and requested precision are independent of time. The density
level, deletions and meshes are all chosen *after* the time. -/
def Law (p : Ranking) :=
  ∀ {F}, Price F → ∀ {ε}, 0 < ε → ∀ J N C r,
    ∀ᶠ T : ℕ in atTop, ∀ α : ℝ, 0 ≤ α → α+ε ≤ 1 → ∃ k b, Scene p F T α ε J N C r k b

variable {p : Ranking} {F : ℕ → ℝ} {T J N C r k b : ℕ} {α ε : ℝ} {d : ℤ}

theorem Scene.band (h : Scene p F T α ε J N C r k b) (hf : Price F) :
    α < mass p blank T (2^k) ∧ ∀ j > k, mass p blank T (2^j) < α + ε := by
  have hh : 0 ≤ drift F k := tsum_nonneg fun _ => hf.nonneg _
  exact ⟨lt_of_le_of_lt (by linarith) h.outer.here, fun j hj =>
    lt_of_le_of_lt (h.outer.after j hj) (by linarith [h.error j hj.le])⟩

theorem gale (hp : Function.Injective p) (h4 : Surge.TailFree p) : Law p := by
  intro F hf ε he J N C r
  obtain ⟨K,hK⟩ := Billow.margin C r
  obtain ⟨R,hR⟩ := radius hp N
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (((far_tail h4).and eventual_shape).and ((depth_grows 1).and (protected_tail h4)))
  filter_upwards [hf.choose hp he (J+K+R+L+7)] with T ht
  intro α ha hb
  obtain ⟨k,hk,h,v⟩ := ht α ha hb
  obtain ⟨⟨g,f⟩,hn,hp'⟩ := hL k (by omega)
  obtain ⟨b,hb',hc,q⟩ := h.dip hf (by omega)
  obtain ⟨a,u⟩ := q.powers hp hp' (by positivity) hc (by omega) hn
  refine ⟨k,b,by omega,h,v,hb',hc,?_,?_,hp',q,a,u,
    q.pulse.quarter hp g (f _ (by positivity) hc)⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc.le r)) (hK k (by omega))
  · intro i hi
    have := Nat.lt_two_pow_self (n := k)
    exact hR _ (by omega)

theorem lattice (hp : Function.Injective p) (h4 : FourFree p) (r : ℤ) (hd : d ≠ 0) :
    Law (fun x => p (r+d*x)) :=
  gale (affine_inj hp r hd) (Surge.global_tail (affine_fourFree h4 r d))

theorem permutation (f : ℕ ≃ ℤ) :
    HasMonotoneAP f 4 ∨ ∀ r d : ℤ, d ≠ 0 → Law (fun x => f.symm (r+d*x)) :=
  or_iff_not_imp_left.mpr fun h4 r _ => lattice f.symm.injective ((fourFree_iff f).mpr h4) r

theorem progression {A : RayMerge.Ray} (ha : Function.Injective A) (ca : RayMerge.Clean A)
    (u : ℕ) {D : ℕ} (hd : 0 < D) : Law (Surge.clock fun i => A (u+D*i)) := by
  apply gale
  · apply Surge.clock_inj
    intro x y he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel (ha he))
  apply Surge.clock_free
  intro a b c e ha₀ ha₁
  apply ca
  · linarith [congrArg (D*·) ha₀]
  · linarith [congrArg (D*·) ha₁]

theorem ray {A : RayMerge.Ray} (ha : Function.Injective A) (ca : RayMerge.Clean A) :
    Law (Surge.clock A) := gale (Surge.clock_inj ha) (Surge.clock_free ca)

theorem clock_swing {A : RayMerge.Ray} {x t : ℕ} :
    Swing (Surge.clock A) (2*T) x t ↔
      (A x < A (x+t) ∧ A (x+t) < A (x+2*t) ∧ A x < T ∧ T ≤ A (x+2*t)) ∨
      (A (x+2*t) < A (x+t) ∧ A (x+t) < A x ∧ A (x+2*t) < T ∧ T ≤ A x) := by
  simp only [Swing,Crosses,Surge.clock_eq]
  omega

end Erdos195.Gale
