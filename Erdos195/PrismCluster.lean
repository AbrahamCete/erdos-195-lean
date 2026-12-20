import Erdos195.PrismStencil

/-! # Exact cuts on stencils of translated intervals -/

namespace Erdos195.Prism
open Mantissa

/-- Distances on the folded cycle of circumference `4*U`. -/
def Covered (U W : ℕ) (E : Finset ℕ) (x : ℤ) : Prop :=
  ∃ m ∈ E, ∃ t : ℤ, |(mag x : ℤ) - m - 4*U*t| ≤ W

private theorem thicken {B q U W : ℕ} {u k z : ℤ} (hB : 4 < B)
    (h : |(B:ℤ)*angle q u - B*(8*U:ℤ)*k| < 8*(U:ℤ))
    (cost : B * q * W + 4*U ≤ B * U)
    (dist : |z-u| ≤ (W:ℤ)) : Near (2*U) (angle q z) := by
  refine ⟨k,?_⟩
  have hb : (0:ℤ) < B := by omega
  have hq : (0:ℤ) ≤ q := by omega
  have hc : (B:ℤ) * q * W + 4*U ≤ B*U := by exact_mod_cast cost
  obtain ⟨hl,hr⟩ := abs_le.mp dist
  have ht := Int.mul_le_mul_of_nonneg_left hr (mul_nonneg hb.le hq)
  have ht' := Int.mul_le_mul_of_nonneg_left hl (mul_nonneg hb.le hq)
  rw [mul_neg] at ht'
  rw [abs_lt] at h
  have he : (B:ℤ)*(angle q z-4*(2*U:ℤ)*k) =
      B*angle q u - B*(8*U:ℤ)*k + 2*(B:ℤ)*q*(z-u) := by unfold angle; ring
  rw [show (2:ℤ)*B*q*(z-u) = 2*(B*q*(z-u):ℤ) by ring] at he
  have he' : (B:ℤ)*(2*U) = 2*(B*U:ℤ) := by ring
  rw [abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ hb.le
  · rw [mul_neg,he']
    omega
  rw [he']
  omega

theorem cluster_chart {S : Set ℤ} {R U V W B : ℕ} (hu : 0 < U)
    (hB : 4 < B) (E : Finset ℕ) (scale : B ^ E.card * R ≤ U)
    (cost : B * B ^ E.card * W + 4*U ≤ B * U)
    (cover : ∀ x ∈ S, R ≤ mag x → mag x < V → Covered U W E x) :
    Nonempty (Chart (fun w => w.Marked S) R U V) := by
  obtain ⟨q,hq,hb,h⟩ := mesh E (show (0:ℤ) < 8*U by omega) (show 0 < B by omega) B
  apply chart_of_near hq ((Nat.mul_le_mul_right R hb).trans scale)
  intro x hx hr hv
  obtain ⟨m,hm,t,ht⟩ := cover x hx hr hv
  obtain ⟨k,hk⟩ := h m hm
  have hc := (Nat.add_le_add_right
    (Nat.mul_le_mul_right W (Nat.mul_le_mul_left B hb)) _).trans cost
  have hh := thicken (z := (mag x:ℤ)-4*U*t) hB hk hc
    (by rwa [show (mag x:ℤ)-4*U*t-m = mag x-m-4*(U:ℤ)*t by ring])
  exact reflect x (hh.shift (t := (q:ℤ)*t) (by unfold angle; ring))

/-- The gap pays per interval centre, not per sampled point. A centre
may represent arbitrarily many translates and both reflected copies. -/
theorem clusters (L : Ladder) (S : Set ℤ) (E : ℕ → Finset ℕ) (W B : ℕ → ℕ)
    (hB : ∀ i, 4 < B i)
    (scale : ∀ i, B i ^ (E i).card * L.R i ≤ L.R (i+1))
    (cost : ∀ i, B i * B i ^ (E i).card * W i + 4*L.R (i+1) ≤ B i * L.R (i+1))
    (cover : ∀ i x, x ∈ S → L.R i ≤ mag x → mag x < L.R (i+2) →
      Covered (L.R (i+1)) (W i) (E i) x) :
    ∃ f : ℕ ≃ ℤ, Cuts L.R f ∧ Avoids S f.symm := by
  apply Ladder.model
  exact fun i => Classical.choice
    (cluster_chart (by have := L.big (i+1); omega)
      (hB i) (E i) (scale i) (cost i) (cover i))

end Erdos195.Prism
