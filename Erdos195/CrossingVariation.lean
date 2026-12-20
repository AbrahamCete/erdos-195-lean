import Erdos195.CrossingPath
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Superlinear travel on long arithmetic progressions -/

open Finset

namespace Erdos195.Travel

/-- The selected visits are to `a, a+d, …, a+N*d`, in any time order. -/
def Visits (p : Ranking) (f : ℕ → ℤ) (T : ℕ) (a : ℤ) (d N : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x ≤ N → p x ≤ T ∧ f (p x) = a+x*d

variable {N n R d T : ℕ} {a : ℤ} {p : Ranking} {f : ℕ → ℤ}

private theorem cell (hv : Visits p f T a d N)
    (x : ℤ) (hx : Pack p 0 N x (x+1) 0 n) :
    n*d ≤ mass (crosses f T) (a+x*d) d := by
  calc
    _ = ∑ _ ∈ range d, n := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      apply hx.through
      · intro u hu hux _
        have := (hv u hu (by omega)).2
        have := mul_le_mul_of_nonneg_right hux (Int.natCast_nonneg d)
        omega
      · intro v hxv hv' _
        obtain ⟨hb,he⟩ := hv v (by omega) hv'
        have hh := mul_le_mul_of_nonneg_right hxv (Int.natCast_nonneg d)
        rw [add_one_mul] at hh
        exact ⟨hb,by omega⟩

/-- A finite estimate with both the grid depth and the jump size free. -/
theorem Grid.travel (hg : Grid n R) (hp : Function.Injective p)
    (hc : Clean p 0 N) (hv : Visits p f T a d N)
    (j k : ℕ) (hN : R^j*k ≤ N) :
    R^j*k*(n*d) ≤ length f T + (R-1)^j*k*(n*d) := by
  let U (x : ℤ) := mass (crosses f T) (a+x*d) d
  let B (x : ℤ) := if U x < n*d then 1 else 0
  have few : mass B 0 (R^j*k) ≤ (R-1)^j*k := by
    refine hg.porous hp hc ?_ ?_ k j 0 le_rfl (by omega)
    · intro s
      unfold B
      split <;> omega
    · intro s hs
      have he : n*d ≤ U s := cell hv s hs
      unfold B
      split <;> omega
  have he : mass U 0 (R^j*k) ≤ length f T := by
    have := cost f T a (R^j*k*d)
    rw [mass_blocks] at this
    simpa [mass,U] using this
  calc
    _ = ∑ _ ∈ range (R^j*k), n*d := by simp
    _ ≤ ∑ i ∈ range (R^j*k), (U (0+(i:ℤ)) + B (0+i)*(n*d)) := by
      apply sum_le_sum
      intro i _
      unfold B
      split <;> simp only [one_mul,zero_mul] <;> omega
    _ = mass U 0 (R^j*k) + mass B 0 (R^j*k)*(n*d) := by
      unfold mass
      rw [sum_add_distrib,sum_mul]
    _ ≤ _ := Nat.add_le_add he (Nat.mul_le_mul_right _ few)

/-- For any desired factor there is a uniform length threshold. The
variation is compared to the full spatial span, not just the number of
sampled points. The ambient path may have omissions and repeats. -/
theorem superlinear (K : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ {p : Ranking} {f : ℕ → ℤ} {T : ℕ} {a : ℤ} {d N : ℕ},
      Function.Injective p → Clean p 0 N → 0 < d → Visits p f T a d N →
      B ≤ N → K*(N*d) ≤ length f T := by
  obtain ⟨R,hg⟩ := grid (4*K)
  let B := R^(R-1)
  have hB : 0 < B := by have := hg.1; unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro p f T a d N hp hc _ hv hN
  let k := N/B
  have hk : B*k ≤ N := Nat.mul_div_le _ _
  have g : N < B*k+B := by
    have he := Nat.mod_add_div N B
    have hr := Nat.mod_lt N hB
    unfold k
    omega
  have hnk : N ≤ 2*(B*k) := by
    have := Nat.le_mul_of_pos_right B (show 0 < k from Nat.div_pos hN hB)
    omega
  have h := hg.travel hp hc hv (R-1) k hk
  have ratio : 2*(R-1)^(R-1) ≤ B := by
    simpa [B] using hg.ratio 1
  have h' := Nat.mul_le_mul_right (k*(K*d)) ratio
  have h'' := Nat.mul_le_mul_right (K*d) hnk
  unfold B at h' h''
  nlinarith

end Erdos195.Travel
