import Erdos195.OneJump

/-!
# Synchronizing all odd step lengths at the left end

For each fixed finite set of steps there are only finitely many
jumps. We may therefore apply the finite chord lemma arbitrarily
far to the left, without needing a common bound for all steps.
-/

namespace Erdos195.Directional

variable {R : RelationZ} {d : ℤ}

theorem finite_jump (h : Directional R) (hd : 0 < d) :
    {x : ℤ | Jump R x d}.Finite := by
  apply Set.Finite.of_injOn (f := fun x : ℤ => x%d) _ _ (Set.finite_Ico 0 d)
  · exact fun _ _ => ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩
  · intro x hx y hy he
    exact h.one_jump hd (Int.dvd_of_emod_eq_zero
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he.symm)) hx hy

theorem clear (h : Directional R) (m : ℕ) :
    ∃ B : ℤ, ∀ x d : ℤ, x ≤ B → 0 < d → d ≤ m →
      (R x (x+d) ↔ ¬ R (x+d) (x+2*d)) := by
  classical
  induction m with
  | zero => exact ⟨0,fun _ _ _ hd hu => by omega⟩
  | succ m ih =>
    obtain ⟨L,hL⟩ := ih
    let d : ℤ := m+1
    have hf := h.finite_jump (d := d) (by unfold d; omega)
    let s := insert L hf.toFinset
    let b := s.min' ⟨L,Finset.mem_insert_self _ _⟩
    refine ⟨b-1,?_⟩
    intro x e hx he hu
    by_cases h₀ : e ≤ m
    · have hbl : b ≤ L := s.min'_le L (Finset.mem_insert_self _ _)
      exact hL x e (by omega) he h₀
    have hed : e = d := by unfold d; omega
    subst e
    refine ⟨fun ha hb => ?_,fun hn => (h.either _ he).resolve_right hn⟩
    have hm : x ∈ s := Finset.mem_insert_of_mem
      (hf.mem_toFinset.mpr (show Jump R x d from ⟨ha,hb⟩))
    have hb' : b ≤ x := s.min'_le _ hm
    omega

def Phase (R : RelationZ) (j : ℤ) := 0 ≤ j ∧ j < 2 ∧
  ∀ d : ℤ, 0 < d → d%2 = 1 → ∃ B : ℤ, ∀ x ≤ B, R x (x+d) ↔ x%2 = j

theorem phase (h : Directional R) : ∃ j, Phase R j := by
  classical
  obtain ⟨B,hB⟩ := h.clear 1
  let j := if R B (B+1) then B%2 else 1-B%2
  have hp (x : ℤ) (hx : x ≤ B) : R x (x+1) ↔ x%2 = j := by
    suffices ∀ n : ℕ, R (B-n) (B-n+1) ↔ (B-n)%2 = j by
      simpa only [show B-((B-x).toNat:ℤ) = x by omega] using this (B-x).toNat
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero,sub_zero]
      unfold j
      by_cases hl : R B (B+1)
      · simp [hl]
      · simp only [hl, ↓reduceIte]
        exact iff_of_false id (by omega)
    | succ n ih =>
      rw [hB _ 1 (by omega) (by decide) (by decide),
        show B-((n+1:ℕ):ℤ)+1 = B-n by omega,
        show B-((n+1:ℕ):ℤ)+2*1 = B-n+1 by omega,ih]
      unfold j
      split <;> omega
  refine ⟨j,by unfold j; split <;> omega,by unfold j; split <;> omega,?_⟩
  intro d hd ho
  obtain ⟨L,hL⟩ := h.clear (2*d).toNat
  refine ⟨min L B-2*d,?_⟩
  intro x hx
  have hs : Segment R x (x+2*d) := by
    refine ⟨h.toLine,?_⟩
    exact fun y t hy ht hu => hL y t (by omega) ht (by omega)
  rw [hs.odd (y := x+d) le_rfl (by omega) (by omega) (by omega),hp x (by omega)]

end Erdos195.Directional
