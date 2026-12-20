import Erdos195.MirrorLinear

/-!
# Simultaneous participation in all symmetric step residue classes

The supply restriction cannot simply be dropped: an entire residue
class may not yet have appeared. The alternative below counts a fixed
fraction of whatever supply is actually available.
-/

open Finset

namespace Erdos195.Mirror

open Runs

variable {p : Ranking} {B : Finset ℤ} {s m d k N O : ℕ}

private theorem repr (hd : 0 < d) (x : ℤ) :
    ∃ i ∈ range d, (d:ℤ) ∣ x-i := by
  have hl := Int.emod_nonneg x (show (d:ℤ) ≠ 0 by omega)
  have hu := Int.emod_lt_of_pos x (show (0:ℤ) < d by omega)
  exact ⟨(x%d).toNat,mem_range.mpr (by omega),by
    rw [Int.toNat_of_nonneg hl];exact Int.dvd_self_sub_emod⟩

/-- A nonempty supply with at least one s-th of the reflection pairs
retained and at most m ordered triples. -/
def Deficient (hp : Function.Injective p) (d s m : ℕ) (h b : ℤ) :=
  0 < #(candidates hp d h b) ∧
  #(candidates hp d h b) ≤ s*(#(candidates hp d h b)-#(arms hp d h b)) ∧
  #(arms hp d h b) ≤ m

theorem deficient_mod (hp : Function.Injective p) {h r b : ℤ} (hr : (d:ℤ) ∣ h-r) :
    Deficient hp d s m h b ↔ Deficient hp d s m r b := by
  have eq1 : candidates hp d h b = candidates hp d r b := by
    ext x
    simp only [mem_candidates,shift_allowed hr]
  have eq2 : arms hp d h b = arms hp d r b := by
    ext x
    simp only [mem_arms,shift_allowed hr]
  unfold Deficient
  rw [eq1,eq2]

theorem proportions (hp : Function.Injective p) (h4 : FourFree p)
    (ht : During p O N B) (hd : 0 < d) (hm : 0 < m)
    (hs : ∀ b ∈ B, ∃ h : ℤ, Deficient hp d s m h b)
    (hn : N ≤ m*9^k) :
    #B ≤ d*d*(32*s*m+3872*m*6^k) := by
  classical
  let F (z : ℕ × ℕ) := B.filter fun b =>
    (d:ℤ) ∣ b-z.1 ∧ Deficient hp d s m z.2 b
  have cover (b : ℤ) (hb : b ∈ B) :
      ∃ z ∈ range d ×ˢ range d, b ∈ F z := by
    obtain ⟨h,hh⟩ := hs b hb
    obtain ⟨i,hi,hi'⟩ := repr hd b
    obtain ⟨j,hj,hj'⟩ := repr hd h
    exact ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,
      mem_filter.mpr ⟨hb,hi',(deficient_mod hp hj').mp hh⟩⟩
  have bound (z : ℕ × ℕ) (_ : z ∈ range d ×ˢ range d) :
      1*#(F z) ≤ 32*s*m+3872*m*6^k := by
    rw [one_mul]
    let W := sample hp (O+N) d z.2 z.1
    have sub : F z ⊆ B := filter_subset _ _
    have eq (b : ℤ) (hb : b ∈ F z) :
        earlier p W b = candidates hp d z.2 b :=
      sample_eq hp (ht _ (sub hb)).2 (mem_filter.mp hb).2.1
    have hf (b : ℤ) (hb : b ∈ F z) : Deficient hp d s m z.2 b :=
      (mem_filter.mp hb).2.2
    apply relative (W := W) hp h4 (ht.sub sub) hm _ _ _ hn
    · intro b hb
      rw [eq b hb]
      exact (hf b hb).1
    · intro b hb
      rw [eq b hb,saved,loss_eq]
      exact (hf b hb).2.1
    · intro b hb
      rw [eq b hb,loss_eq]
      exact (hf b hb).2.2
  simpa only [one_mul,card_product,card_range] using union_price F cover bound

/-- At every width N≥C all but N/D visits satisfy the following for
every signed residue pair: either >N/C arms or fewer than one s-th of
the nonempty supply fail to be arms. -/
theorem simultaneous (s d D : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, 0 < C ∧ ∀ {p : Ranking} (hp : Function.Injective p), FourFree p →
      ∀ {O N : ℕ} {B : Finset ℤ}, C ≤ N → During p O N B →
        (∀ b ∈ B, ∃ h : ℤ, 0 < #(candidates hp d h b) ∧
          #(candidates hp d h b) ≤ s*(#(candidates hp d h b)-#(arms hp d h b)) ∧
          C*#(arms hp d h b) ≤ N) → D*#B ≤ N := by
  obtain ⟨k,hk⟩ := tune (2*D*d*d*(32*s+3872))
  refine ⟨9^k,by positivity,?_⟩
  intro p hp h4 O N B hN ht hb
  obtain ⟨m,hm,hlo,hhi⟩ := block_size hN
  have hs (b : ℤ) (h : b ∈ B) : ∃ h : ℤ, Deficient hp d s m h b := by
    obtain ⟨z,h1,h2,h3⟩ := hb b h
    refine ⟨z,h1,h2,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 9^k by positivity)
    rw [mul_comm _ m]
    exact h3.trans hlo
  have hh := Nat.mul_le_mul_left D (proportions hp h4 ht hd hm hs hlo)
  have hv := Nat.mul_le_mul_left (D*d*d*32*s*m) (show 0 < 6^k by positivity)
  nlinarith only [hh,hv,Nat.mul_le_mul_left m hk,hhi]

end Erdos195.Mirror
