import Erdos195.CableFan

/-! # Charging a remote interval to source prices -/

namespace Erdos195.Cable
open Finset

noncomputable def bundle (u : ℝ) (Q D n : ℕ) := by
  classical
  exact (Ico (3*D) (4*D)).filter (Reach u Q n)

variable {u : ℝ} {Q D n : ℕ} {P : ℕ → Prop} {s : Finset ℕ}

theorem mem_bundle {y} : y ∈ bundle u Q D n ↔ (3*D ≤ y ∧ y < 4*D) ∧ Reach u Q n y := by
  classical
  simp [bundle]

theorem charge (p : 3/2 ≤ u) (big : 8*Q ≤ n) (np : 0 < n) :
    n*(bundle u Q D n).card ≤ 4*D*(Q+1) := by
  let b := bundle u Q D n
  by_cases ne : b.Nonempty
  · let m := b.min' ne
    obtain ⟨⟨ml,mh⟩,a⟩ := mem_bundle.mp (show m ∈ bundle u Q D n from b.min'_mem ne)
    have cheap : n ≤ 4*D := by
      obtain ⟨j,l,_⟩ := a
      have q : (n:ℝ) ≤ m := le_trans (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (show 1 ≤ u by linarith))) l
      exact le_trans (by exact_mod_cast q : n ≤ m) mh.le
    have le : b ⊆ Icc m (m+4*D*Q/n) := by
      intro y h
      obtain ⟨⟨l,r⟩,f⟩ := mem_bundle.mp h
      have v := diameter p big ml mh l r a f
      rw [mul_comm] at v
      have := (Nat.le_div_iff_mul_le np).mpr v
      exact mem_Icc.mpr ⟨b.min'_le _ h,by omega⟩
    have size := card_le_card le
    rw [Nat.card_Icc,add_assoc,Nat.add_sub_cancel_left] at size
    calc
      _ ≤ n*(4*D*Q/n+1) := Nat.mul_le_mul_left n size
      _ ≤ 4*D*Q+n := by rw [mul_add,mul_one];exact Nat.add_le_add (Nat.mul_div_le ..) le_rfl
      _ ≤ _ := by rw [mul_add,mul_one];omega
  rw [show bundle u Q D n=∅ from not_nonempty_iff_eq_empty.mp ne]
  simp

theorem cover (p : 3/2 ≤ u) (dp : 0 < D)
    (good : ∀ i ∈ s, 0 < i ∧ 8*Q ≤ i ∧ P i)
    (all : ∀ y : ℕ, 3*D ≤ y → y < 4*D → ∃ n ∈ s, Reach u Q n y) :
    1 ≤ (4*((Q:ℝ)+1))*(∑ i ∈ s, fee P i) := by
  have c : Ico (3*D) (4*D) ⊆ s.biUnion (bundle u Q D) := by
    intro y h
    obtain ⟨l,r⟩ := mem_Ico.mp h
    obtain ⟨n,w,v⟩ := all y l r
    exact mem_biUnion.mpr ⟨n,w,mem_bundle.mpr ⟨⟨l,r⟩,v⟩⟩
  have b := (card_le_card c).trans card_biUnion_le
  rw [Nat.card_Ico,show 4*D-3*D=D by omega] at b
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < D by positivity)
  rw [mul_one,←mul_assoc,mul_sum]
  calc
    (D:ℝ) ≤ ∑ i ∈ s, ((bundle u Q D i).card:ℝ) := by exact_mod_cast b
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨ip,v,j⟩ := good i hi
      simp only [fee,j,↓reduceIte,mul_one_div]
      rw [le_div_iff₀ (by positivity),mul_comm]
      rw [show (D:ℝ)*(4*(Q+1))=4*D*(Q+1) by ring]
      exact_mod_cast charge (D := D) p v ip

end Erdos195.Cable
