import Erdos195.FoamRun

/-! # Logarithmic masks for co-landing fans on the entire signed lattice -/

namespace Erdos195.Foam
open Erdos195.Cable Erdos195.Crane Finset

open Erdos195.RayMerge Erdos195.Bow

variable {p : Ranking} {x z d : ℤ} {k g y : ℕ}

theorem mask (a : Function.Injective p) (h : FourFree p) (z : ℤ)
    (w : d ≠ 0) (l : 0 < k) (u : k ≤ 2) (J : ℕ) {C : ℕ}
    (b : ∀ A : Ray, Function.Injective A → ∃ E : Finset ℕ, E.card ≤ C ∧
      ∀ y : ℕ, ¬ Fan A k ((k+1)^(J+1)) (y+1) → y%(k+1)^(J+1) ∈ E) :
    Frugal ((k+1)^(J+1)) C (fun n => Strong p (z+d*n) d k ((k+1)^J)) := by
  apply Frugal.global (by positivity)
  intro x
  let Z := z+d*(x+1)
  obtain ⟨E,v,r⟩ := b _ (right_inj (affine_inj a Z w))
  refine ⟨E,v,fun y j => r y (fun f => j ?_)⟩
  rw [pow_succ'] at f
  convert f.strong a h w l u using 1
  unfold Z;ring

theorem peak (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0)
    (J : ℕ) : Frugal (2^(J+1)) 1 (fun n => Strong p (z+d*n) d 1 (2^J)) :=
  mask a h z w (by decide : 0<1) (by decide) J fun _ i => binary i _

theorem valley (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0)
    (J : ℕ) : Frugal (3^(J+1)) (J+2) (fun n => Strong p (z+d*n) d 2 (3^J)) :=
  mask a h z w (by decide : 0<2) le_rfl J fun _ i => ternary i _

def Paired (p : Ranking) (x d : ℤ) (k g : ℕ) :=
  Strong p x d k g ∧ Strong p x (-d) k g

theorem paired_peak (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0)
    (J : ℕ) : Frugal (2^(J+1)) 2 (fun n => Paired p (z+d*n) d 1 (2^J)) := by
  have v := (peak a h z w J).both (peak a h z (neg_ne_zero.mpr w) J).mirror
  simpa only [neg_mul_neg,Paired] using v

theorem paired_valley (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0)
    (J : ℕ) : Frugal (3^(J+1)) (2*(J+2)) (fun n => Paired p (z+d*n) d 2 (3^J)) := by
  have v := (valley a h z w J).both (valley a h z (neg_ne_zero.mpr w) J).mirror
  simpa only [neg_mul_neg,Paired,two_mul] using v

end Erdos195.Foam
