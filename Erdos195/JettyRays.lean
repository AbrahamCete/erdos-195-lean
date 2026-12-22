import Erdos195.JettyPath
import Erdos195.ReefTimes

/-! # The sub-square-root exclusion test in the two original clocks -/

namespace Erdos195.Jetty
open Filter Swell Reef RayMerge

def Law (p : Ranking) := ∀ a : Code,
  (∀ r d c e, 0 < d → Odd e → ∃ z, |z| ≤ 2^700 ∧ z%2 = 1 ∧ Repeats p a r d c e z) ∧
  ∀ ρ : ℕ → ℕ, Tendsto ρ atTop atTop → ∃ Y, Follows a.rule ρ Y ∧ Travels p Y

variable {p : Ranking} {A B : Ray} {r d y z : ℤ} {j L S T : ℕ}

theorem jetty (hp : Function.Injective p) (h4 : FourFree p) : Law p := by
  intro a
  refine ⟨fun r _ c _ hd he => fixed a hp h4 r hd c he,?_⟩
  intro ρ hρ
  obtain ⟨Y,hY,h⟩ := path a hρ (P := fun _ => p) (fun _ => hp) (fun _ => h4)
  exact ⟨Y,hY,h 0⟩

theorem permutation (f : ℕ ≃ ℤ) :
    HasMonotoneAP f 4 ∨ Law f.symm :=
  or_iff_not_imp_left.mpr fun h4 => jetty f.symm.injective ((fourFree_iff f).mpr h4)

theorem pull (h : swath p r d z (L+1) S j y)
    (hd : 0 < d) (ht : Same A (right p) ∧ Same B (left p))
    (hl : ∀ x, S ≤ p x → T ≤ both A B x) : swath (both A B) r d z L T j y := by
  have hx : 0 < |r+d*y| := abs_pos.mpr (left_ne_zero_of_mul h.1.ne')
  have hh : Hit p 1 r d z S j y := by
    refine ⟨h.1,?_,h.2.2⟩
    rw [Nat.sub_self,pow_zero,one_mul]
    exact (le_mul_of_one_le_left (abs_nonneg _) (by omega : (1:ℤ) ≤ ↑(L+1:ℕ))).trans
      (h.2.1.bound (by decide) hx)
  exact ⟨h.1,(weaken h (Nat.le_succ L) le_rfl).2.1,(hh.pull hd ht hl).2.2⟩

theorem pair (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : Clean A) (cb : Clean B) (nc : NoCross A B) : Law (both A B) := by
  obtain ⟨p,hp,h4,ht⟩ := (merge_iff ha hb).mpr ⟨ca,cb,nc⟩
  intro a
  obtain ⟨hf,hu⟩ := jetty hp h4 a
  constructor
  · intro r d c e hd he
    obtain ⟨z,hz,ho,hw⟩ := hf r d c e hd he
    refine ⟨z,hz,ho,fun J L T => ?_⟩
    obtain ⟨S,hs⟩ := later ha hb ht T
    obtain ⟨j,y,hj,hc,h⟩ := hw J (L+1) S
    exact ⟨j,y,hj,hc,pull h hd ht hs⟩
  intro ρ hρ
  obtain ⟨Y,hY,h⟩ := hu ρ hρ
  refine ⟨Y,hY,?_⟩
  intro r d c e hd he
  obtain ⟨z,hz,ho,hw⟩ := h r d c e hd he
  refine ⟨z,hz,ho,fun J L T => ?_⟩
  obtain ⟨S,hs⟩ := later ha hb ht T
  obtain ⟨j,y,hj,hc,hh⟩ := hw J (L+1) S
  exact ⟨j,y,hj,hc,pull hh hd ht hs⟩

theorem rectangle (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : Clean A) (cb : Clean B) (h : ¬ Law (both A B)) :
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x := by
  by_contra! hh
  exact h (pair ha hb ca cb hh)

end Erdos195.Jetty
