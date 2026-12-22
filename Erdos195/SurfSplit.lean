import Erdos195.SurfRows

/-! # Splitting, translating and repeating residue tests -/

namespace Erdos195.Surf
open Erdos195.Span Finset

def Period (P : ℤ → Prop) (k : ℕ) := ∀ {x y : ℤ}, 2^k ∣ x-y → P x → P y

variable {k i j : ℕ} {a b d m r s x : ℤ} {A B : ℤ → Prop} {f g : ℤ → ℝ}

theorem Period.same (h : Period A k) {y : ℤ} (he : x%2^k = y%2^k) : A x ↔ A y :=
  ⟨h (Int.modEq_iff_dvd.mp (show y ≡ x [ZMOD 2^k] from he.symm)),
    h (Int.modEq_iff_dvd.mp he)⟩

theorem Period.mod (h : Period A k) (x : ℤ) : A (x%2^k) ↔ A x :=
  h.same (Int.emod_emod _ _)

private theorem divmod (hd : 0 < d) (hx : x ∈ row (d*m)) :
    (x%d,x/d) ∈ row d ×ˢ row m := by
  obtain ⟨hl,hu⟩ := mem_row.mp hx
  rw [mem_product]
  exact ⟨mem_row.mpr ⟨Int.emod_nonneg _ hd.ne',Int.emod_lt_of_pos _ hd⟩,
    mem_row.mpr ⟨Int.ediv_nonneg hl hd.le,(Int.ediv_lt_iff_lt_mul hd).mpr
      (by rw [mul_comm];exact hu)⟩⟩

private theorem combine (hd : 0 < d) (hr : r ∈ row d) (hs : s ∈ row m) :
    r+d*s ∈ row (d*m) ∧ (r+d*s)%d=r ∧ (r+d*s)/d=s := by
  obtain ⟨hl,hu⟩ := mem_row.mp hr
  obtain ⟨ha,hb⟩ := mem_row.mp hs
  have hc := mul_le_mul_of_nonneg_left (show s+1 ≤ m by omega) hd.le
  rw [mul_add,mul_one] at hc
  refine ⟨mem_row.mpr ⟨by positivity,by omega⟩,?_,?_⟩
  · rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt hl hu]
  rw [Int.add_mul_ediv_left _ _ hd.ne',Int.ediv_eq_zero_of_lt hl hu,zero_add]

theorem sum_row (hd : 0 < d) (m : ℤ) (f : ℤ → ℝ) :
    ∑ x ∈ row (d*m), f x = ∑ r ∈ row d, ∑ s ∈ row m, f (r+d*s) := by
  rw [←sum_product (f := fun z : ℤ × ℤ => f (z.1+d*z.2))]
  refine sum_bij' (fun x _ => (x%d,x/d)) (fun z _ => z.1+d*z.2)
    (fun _ hx => divmod hd hx) (fun z hz => (combine hd (mem_product.mp hz).1
      (mem_product.mp hz).2).1) (fun x _ => Int.emod_add_mul_ediv _ _) ?_ ?_
  · rintro ⟨a,b⟩ hz
    obtain ⟨_,ha,hb⟩ := combine hd (mem_product.mp hz).1 (mem_product.mp hz).2
    exact Prod.ext ha hb
  intro x _
  simp only [Int.emod_add_mul_ediv]

theorem avg_split (k i : ℕ) (f : ℤ → ℝ) :
    avg (k+i) f = avg k fun r => avg i fun s => f (r+2^k*s) := by
  unfold avg
  rw [pow_add,pow_add,sum_row (by positivity)]
  simp only [div_eq_mul_inv,←sum_mul,mul_inv_rev,←mul_assoc]

theorem frac_split (k i : ℕ) (A : ℤ → Prop) :
    frac (k+i) A = avg k fun r => frac i fun s => A (r+2^k*s) := avg_split _ _ _

theorem Period.repeat (h : Period A k) (hk : k ≤ i) : frac i A = frac k A := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [frac_split]
  have hs : ∀ r : ℤ, frac j (fun s => A (r+2^k*s)) = flag A r := by
    intro r
    have hh : ∀ s : ℤ, A (r+2^k*s) ↔ A r := fun s => h.same (Int.add_mul_emod_self_left ..)
    by_cases hr : A r
    · rw [frac_all (fun s _ => (hh s).mpr hr),flag,ite_eq_left hr]
    rw [frac_none (fun s _ g => hr ((hh s).mp g)),flag,ite_eq_right hr]
  simp_rw [hs]
  rfl


theorem Period.shift (h : Period A k) (s : ℤ) :
    frac k (fun x => A (s+x)) = frac k A := by
  unfold frac avg
  congr 1
  refine sum_bij' (fun x _ => (s+x)%2^k) (fun y _ => (y-s)%2^k)
    (fun _ _ => mem_mod _ _) (fun _ _ => mem_mod _ _) ?_ ?_ ?_
  · intro x hx
    rw [Int.emod_sub_emod,add_sub_cancel_left]
    exact Int.emod_eq_of_lt (mem_row.mp hx).1 (mem_row.mp hx).2
  · intro y hy
    rw [Int.add_emod_emod,add_sub_cancel]
    exact Int.emod_eq_of_lt (mem_row.mp hy).1 (mem_row.mp hy).2
  intro x _
  simp only [flag]
  rw [h.mod]

theorem Period.neg (h : Period A k) : frac k (fun x => A (-x)) = frac k A := by
  unfold frac avg
  congr 1
  have inv (x : ℤ) (hx : x ∈ row (2^k)) : -(-x%2^k)%2^k = x := by
    rw [← zero_sub,Int.sub_emod_emod,zero_sub,neg_neg]
    exact Int.emod_eq_of_lt (mem_row.mp hx).1 (mem_row.mp hx).2
  refine sum_bij' (fun x _ => -x%2^k) (fun x _ => -x%2^k)
    (fun _ _ => mem_mod _ _) (fun _ _ => mem_mod _ _) inv inv ?_
  intro x _
  simp only [flag]
  rw [h.mod]

end Erdos195.Surf
