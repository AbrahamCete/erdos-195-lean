import Erdos195.ShoalBreak

/-! # Removing the cumulative count from the divergence test -/

namespace Erdos195.Shoal
open Finset Surge

def Dues (Γ : ℕ → ℕ) (B : Tags) := Cheap fun j => Γ j*(B j).card

/-- On blocks of J bits the weight grows strictly more slowly than
the number of residues. -/
structure Slow (Γ : ℕ → ℕ) (J : ℕ) : Prop where
  mono : Monotone Γ
  half : ∀ i, 2*Γ (i+J) ≤ 2^J*Γ i

variable {Γ : ℕ → ℕ} {B : Tags} {J : ℕ}

private noncomputable def extras (Γ : ℕ → ℕ) (B : Tags) (J i : ℕ) :=
  ∑ j ∈ range J, (2:ℝ)^J*((Γ (i+(j+1))*(B (i+(j+1))).card:ℕ):ℝ)/2^(i+(j+1))

private theorem Dues.extra (ht : Dues Γ B) (J : ℕ) : Summable (extras Γ B J) := by
  unfold extras
  apply summable_sum
  intro j _
  unfold Dues Cheap at ht
  have hh := ((summable_nat_add_iff (j+1)).mpr ht).mul_left ((2:ℝ)^J)
  exact hh.congr fun i => (mul_div_assoc _ _ _).symm

private theorem Slow.row (h : Slow Γ J) (B : Tags) (i : ℕ) :
    loadAt Γ B (i+J) ≤ (1/2)*loadAt Γ B i + extras Γ B J i := by
  have he : volume B (i+J) = volume B i + ∑ j ∈ range J, (B (i+(j+1))).card := by
    unfold volume
    rw [show i+J+1=i+1+J by omega,sum_range_add]
    simp only [←Nat.add_assoc,Nat.add_right_comm i 1]
  have hv : 2*(Γ (i+J):ℝ) ≤ 2^J*Γ i := by exact_mod_cast h.half i
  unfold loadAt
  rw [he,Nat.cast_add,Nat.cast_sum,mul_add,add_div]
  refine add_le_add ?_ ?_
  · rw [pow_add];field_simp
    linarith only [mul_le_mul_of_nonneg_right hv
      (by positivity : 0 ≤ (volume B i:ℝ))]
  rw [div_eq_mul_inv,mul_sum,sum_mul]
  apply sum_le_sum
  intro j hj
  rw [←div_eq_mul_inv,Nat.cast_mul,←mul_assoc]
  have ht : (Γ i:ℝ) ≤ Γ (i+(j+1)) := by exact_mod_cast h.mono (Nat.le_add_right i _)
  have ht' : (Γ (i+J):ℝ) ≤ 2^J*Γ (i+(j+1)) := by
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 2^J),
      Nat.cast_nonneg (α := ℝ) (Γ (i+J))]
  have hh := mem_range.mp hj
  gcongr <;> norm_num;omega

theorem Dues.summable (ht : Dues Γ B) (h : Slow Γ J) : Summable (loadAt Γ B) := by
  apply summable_of_sum_range_le
    (c := 2*((∑ i ∈ range J, loadAt Γ B i)+∑' i, extras Γ B J i)) (loadAt_nonneg Γ B)
  intro n
  have he := sum_le_sum (s := range n) fun i _ => h.row B i
  rw [sum_add_distrib,←mul_sum] at he
  have hl : ∑ i ∈ range n, loadAt Γ B i ≤ ∑ i ∈ range (J+n), loadAt Γ B i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => loadAt_nonneg _ _ _)
  rw [sum_range_add] at hl
  simp only [Nat.add_comm J] at hl
  have hh := (ht.extra J).sum_le_tsum (range n) (fun _ _ => by
    unfold extras;exact sum_nonneg fun _ _ => by positivity)
  linarith

end Erdos195.Shoal
