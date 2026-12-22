import Erdos195.ReefFixed

/-!
# Adaptive block rules

In each block of N low-to-high digits, the first two are chosen
freely. The rule is then allowed to specify all the others, using the
entire prefix so far. The score counts only *completed* blocks.
-/

namespace Erdos195.Reef

structure Rule (N : ℕ) where
  size : 2 ≤ N
  good : ℕ → ℤ → Prop
  localize : ∀ {i : ℕ} {x y : ℤ}, (2:ℤ)^(N*(i+1)) ∣ x-y → (good i x ↔ good i y)
  complete : ∀ (i : ℕ) (r : ℤ), ∃ z, good i (r+2^(N*i+2)*z)

namespace Rule
variable {N : ℕ} (a : Rule N)

/-- Number of exceptional blocks among the first i. -/
noncomputable def misses (i : ℕ) (r : ℤ) := by
  classical
  exact ((Finset.range i).filter (fun j => ¬a.good j r)).card

theorem mono {i j : ℕ} (r : ℤ) (h : i ≤ j) : a.misses i r ≤ a.misses j r := by
  classical
  refine Finset.card_le_card fun m hm => ?_
  obtain ⟨hl,hu⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.range_mono h hl,hu⟩

theorem same {i : ℕ} {x y : ℤ} (h : (2:ℤ)^(N*i) ∣ x-y) :
    a.misses i x = a.misses i y := by
  classical
  unfold misses
  congr 1
  apply Finset.filter_congr
  intro j hj
  exact not_congr (a.localize ((pow_dvd_pow _ (Nat.mul_le_mul_left N
    (Finset.mem_range.mp hj))).trans h))

theorem count (i : ℕ) (r : ℤ) : a.misses (i+1) r ≤ a.misses i r + 1 ∧
    (a.good i r → a.misses (i+1) r = a.misses i r) := by
  classical
  by_cases h : a.good i r <;> simp [misses,Finset.range_add_one,Finset.filter_insert,h]

noncomputable def cost (k : ℕ) (r : ℤ) := N*a.misses (k/N) r+k%N

theorem atBlock (i : ℕ) (r : ℤ) : a.cost (N*i) r = N*a.misses i r := by
  have hn := a.size
  simp [cost,Nat.mul_div_cancel_left _ (show 0<N by omega)]

private theorem next (k : ℕ) (r : ℤ) : a.cost (k+1) r ≤ a.cost k r + 1 := by
  have hn : 0 < N := by have := a.size;omega
  have hl : k/N ≤ (k+1)/N := Nat.div_le_div_right (Nat.le_succ k)
  have hu : (k+1)/N ≤ k/N+1 := by
    have := Nat.div_le_div_right (show k+1 ≤ k+N by omega) (c := N)
    rwa [Nat.add_div_right _ hn] at this
  unfold cost
  have h := Nat.mod_add_div k N
  have h' := Nat.mod_add_div (k+1) N
  rcases Nat.eq_or_lt_of_le hl with he|he
  · rw [←he] at h' ⊢
    omega
  rw [show (k+1)/N=k/N+1 by omega,Nat.mul_succ] at h'
  rw [show (k+1)/N=k/N+1 by omega]
  have hw := Nat.mul_le_mul_left N (a.count (k/N) r).1
  rw [Nat.mul_succ] at hw
  omega

noncomputable def guide : Guide N where
  size := a.size
  cost := a.cost
  zero _ := by simp [cost,misses]
  congr := by
    intro k x y h
    unfold cost
    rw [a.same ((pow_dvd_pow _ (Nat.mul_div_le k N)).trans h)]
  step := a.next
  lift := by
    rintro _ r ⟨i,rfl⟩
    obtain ⟨z,hz⟩ := a.complete i r
    let x := r+2^(N*i+2)*z
    have he : (2:ℤ)^(N*i) ∣ x-r := ⟨2^2*z,by unfold x;rw [pow_add];ring⟩
    refine ⟨z,?_⟩
    rw [←Nat.mul_succ,a.atBlock,a.atBlock,(a.count i x).2 hz,a.same he]

end Rule

end Erdos195.Reef
