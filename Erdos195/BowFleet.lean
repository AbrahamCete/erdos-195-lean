import Erdos195.BowMask

/-! # Simultaneous harmonic words for finite lists of charts, at polynomial cost -/

namespace Erdos195.Bow
open Erdos195.Cable Erdos195.RayMerge Finset

variable {M C : ℕ} {P : ℤ → Prop} {ι : Type}

theorem Frugal.fleet (s : Finset ι) (V : ι → ℤ → Prop)
    (h : ∀ i ∈ s, Frugal M C (V i)) :
    Frugal M (s.card*C) (fun x => ∀ i ∈ s, V i x) := by
  classical
  have v (i : ι) : ∃ t : Finset ℤ, t.card ≤ C ∧
      (i ∈ s → ∀ x : ℤ, ¬V i x → x % (M:ℤ) ∈ t) := by
    by_cases q : i ∈ s
    · obtain ⟨t,c,f⟩ := h i q
      exact ⟨t,c,fun _ => f⟩
    exact ⟨∅,by simp,fun g => False.elim (q g)⟩
  choose t c f using v
  refine ⟨s.biUnion t,?_,fun x b => ?_⟩
  · calc
      _ ≤ ∑ i ∈ s, (t i).card := card_biUnion_le
      _ ≤ ∑ _ ∈ s, C := sum_le_sum fun i _ => c i
      _ = _ := by simp
  push Not at b
  obtain ⟨i,p,e⟩ := b
  exact mem_biUnion.mpr ⟨i,p,f i p x e⟩

theorem Frugal.pick (h : Frugal M C P) (v : C < M) :
    ∃ r : ℤ, 0 ≤ r ∧ r < M ∧ ∀ n : ℤ, P (r+M*n) := by
  obtain ⟨s,c,f⟩ := h
  have d : s.card < (Ico (0:ℤ) M).card := by rw [Int.card_Ico];omega
  obtain ⟨r,q,e⟩ := exists_mem_notMem_of_card_lt_card d
  obtain ⟨b,t⟩ := mem_Ico.mp q
  refine ⟨r,b,t,fun i => ?_⟩
  by_contra x
  have u := f _ x
  rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt b t] at u
  exact e u

theorem fleet (s : Finset ι) (p : ι → Ranking) (z d : ι → ℤ)
    (a : ∀ i ∈ s, Function.Injective (p i)) (h : ∀ i ∈ s, FourFree (p i))
    (w : ∀ i ∈ s, d i ≠ 0) (j : ℕ) :
    Frugal (3^j) (s.card*(2*(1+2^j))) (fun n =>
      ∀ i ∈ s, Full (p i) (z i+d i*n) (d i)) :=
  Frugal.fleet s (fun i n => Full (p i) (z i+d i*n) (d i))
    (fun i e => full (a i e) (h i e) _ (w i e) j)

theorem simultaneous (s : Finset ι) (p : ι → Ranking) (z d : ι → ℤ)
    (a : ∀ i ∈ s, Function.Injective (p i)) (h : ∀ i ∈ s, FourFree (p i))
    (w : ∀ i ∈ s, d i ≠ 0) {j : ℕ} (size : s.card*(2*(1+2^j)) < 3^j) :
    ∃ r : ℤ, 0 ≤ r ∧ r < 3^j ∧ ∀ n : ℤ, ∀ i ∈ s,
      Full (p i) (z i+d i*(r+3^j*n)) (d i) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (fleet s p z d a h w j).pick size

end Erdos195.Bow
