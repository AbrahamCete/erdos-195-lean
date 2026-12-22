import Erdos195.ShoalCells

/-! # Funding an infinite tree by a single convergent series -/

namespace Erdos195.Shoal
open Finset Branch Filter

/-- Cut off the series at level m, but sort absolute tags into k-bit cells. -/
noncomputable def reserve (Γ : ℕ → ℕ) (B : Tags) (m k : ℕ) (r : ℤ) :=
  ∑' i : ℕ, loadAt Γ (inside B k r) (i+m)

noncomputable def tax (Γ : ℕ → ℕ) (B : Tags) (E : ℝ) : Weight :=
  fun k r => (8*E)*reserve Γ B k k r

variable {Γ : ℕ → ℕ} {B : Tags} {E : ℝ}
variable (ht : Summable (loadAt Γ B))

theorem reserve_nonneg (Γ : ℕ → ℕ) (B : Tags) (m k : ℕ) (r : ℤ) :
    0 ≤ reserve Γ B m k r := tsum_nonneg fun _ => loadAt_nonneg _ _ _

include ht in
theorem reserve_series (m k : ℕ) (r : ℤ) :
    Summable fun i => loadAt Γ (inside B k r) (i+m) := by
  apply (summable_nat_add_iff m).mpr
  apply ht.of_nonneg_of_le (loadAt_nonneg _ _)
  intro i
  unfold loadAt
  have hh := inside_bound B k r i
  gcongr

include ht in
theorem reserve_split (m k : ℕ) (r z : ℤ) :
    reserve Γ B m (k+1) (2^k*z+r)+reserve Γ B m (k+1) (2^k*(1-z)+r) ≤
    reserve Γ B m k r := by
  unfold reserve
  rw [←(reserve_series ht _ _ _).tsum_add (reserve_series ht _ _ _)]
  apply ((reserve_series ht _ _ _).add (reserve_series ht _ _ _)).tsum_le_tsum _
    (reserve_series ht _ _ _)
  intro i
  unfold loadAt
  rw [←add_div,←mul_add,←Nat.cast_add]
  have hh := inside_split B k r z (i+m)
  gcongr

include ht in
theorem tax_split (he : 0 ≤ E) (k : ℕ) (r z : ℤ) :
    tax Γ B E (k+1) (2^k*z+r)+tax Γ B E (k+1) (2^k*(1-z)+r) ≤ tax Γ B E k r := by
  unfold tax
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (reserve_split ht (k+1) k r z).trans ?_
  unfold reserve
  rw [(reserve_series ht k k r).tsum_eq_zero_add]
  simp only [Nat.succ_add, Nat.add_succ]
  exact le_add_of_nonneg_left (loadAt_nonneg _ _ _)

include ht in
theorem reserve_light (m k : ℕ) :
    ∃ r : ℤ, reserve Γ B m k r*2^k ≤ ∑' i : ℕ, loadAt Γ B (i+m) := by
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    rw [pow_zero,mul_one]
    have he : inside B 0 0 = B := by funext i;simp [inside,cell]
    rw [reserve,he]
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih
    have hh := reserve_split ht m k r 0
    simp only [mul_zero,zero_add,sub_zero,mul_one] at hh
    rw [pow_succ]
    have he := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^k)
    by_contra! h
    linarith [h r,h (2^k+r)]

include ht in
theorem tax_light (he : 0 ≤ E) : ∃ k r, tax Γ B E k r*2^(k+28) ≤ 1 := by
  have hv := (tendsto_sum_nat_add (loadAt Γ B)).const_mul (8*E*2^28)
  rw [mul_zero] at hv
  obtain ⟨k,hk⟩ := (hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).exists
  obtain ⟨r,hr⟩ := reserve_light ht k k
  refine ⟨k,r,?_⟩
  unfold tax;rw [pow_add]
  have hh := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 8*E*2^28)
  exact le_trans (by apply le_of_eq;ring) (hh.trans hk.le)


theorem tax_transpose (Γ : ℕ → ℕ) (B : Tags) (E : ℝ) :
    tax Γ (transpose B) E = reverse (tax Γ B E) := by
  funext k r
  simp only [tax,reserve,reverse,loadAt,inside_transpose]

include ht in
theorem tax_small (he : 0 ≤ E) (hw : Monotone Γ) {k : ℕ} {r : ℤ}
    (hc : tax Γ B E k r * 2^k ≤ 8) : Small Γ (shade B k r) E := by
  have hh (i : ℕ) : loadAt Γ (shade B k r) i ≤
      loadAt Γ (inside B k r) (i+k)*2^k := by
    unfold loadAt
    rw [pow_add]
    have hl := hw (by omega : i ≤ i+k)
    have hv := shade_bound B k r i
    field_simp
    gcongr
  intro s
  have hu := sum_le_sum (s := s) (fun i _ => hh i)
  rw [←sum_mul] at hu
  have hj : (∑ i ∈ s, loadAt Γ (inside B k r) (i+k)) ≤ reserve Γ B k k r :=
    (reserve_series ht k k r).sum_le_tsum s (fun _ _ => loadAt_nonneg _ _ _)
  have he' := mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_right hj (by positivity))) he
  unfold tax at hc
  linarith

end Erdos195.Shoal
