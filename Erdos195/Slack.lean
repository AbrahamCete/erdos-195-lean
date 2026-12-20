import Erdos195.Criterion

/-!
# Local errors in the binary-tail criterion

A direction is narrow at a node if its exposed pairs fit in a K by K
rectangle of old points. The rectangle may depend on the node and cut.
We will rule out keeping one direction narrow at *every* node.
-/

namespace Erdos195

def Narrow (p : Ranking) (n K : ℕ) (j : ℤ) : Prop :=
  ∃ A B : Finset ℤ, A.card ≤ K ∧ B.card ≤ K ∧
    ∀ a b, b%2 = j → Exposed p n a b → a ∈ A ∧ b ∈ B

def Soft (p : Ranking) (n K : ℕ) : Prop :=
  Closed p n ∧ AtNodes (fun q => Narrow q n K 0 ∨ Narrow q n K 1) p

variable {p : Ranking} {n K : ℕ} {j : ℤ}

theorem Quiet.narrow (h : Quiet p n j) : Narrow p n K j :=
  ⟨∅,∅,by simp,by simp,fun a b hb he => (h a b hb he).elim⟩

theorem Good.soft (h : Good p n) : Soft p n K :=
  ⟨h.1,fun k r => (h.2 k r).imp Quiet.narrow Quiet.narrow⟩

theorem Soft.descend (h : Soft p n K) (j : ℤ) : Soft (child p j) n K := by
  refine ⟨?_, AtNodes.descend h.2 j⟩
  have he : child p j = zoom p 1 j := by funext x; simp [zoom, child]
  rw [he]
  exact h.1.zoom 1 j

namespace Cascade

theorem escape (s : Finset ℤ) (u : ℕ → ℤ) (hs : s.card ≤ K)
    (hu : ∀ i j : ℕ, i ≤ K → j ≤ K → u i = u j → i = j) :
    ∃ i ≤ K, u i ∉ s := by
  by_contra! h
  have hcard : (Finset.range (K+1)).card ≤ s.card := by
    apply Finset.card_le_card_of_injOn u
    · intro i hi
      exact h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    · intro i hi j hj
      exact hu i j (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [Finset.card_range] at hcard
  omega

/-- Among the pairs of lifts, one pair avoids both exception sets. -/
theorem pick {g : ℤ} (hg : 0 ≤ g) (hg' : g < 2)
    (s : Finset ℤ) (hs : s.card ≤ 2*K) :
    ∃ r : ℤ, r%2 = g ∧ 0 ≤ r ∧ r < 8*((K:ℤ)+1) ∧ r ∉ s ∧ r+8*((K:ℤ)+1) ∉ s := by
  let u (i : ℕ) := g+2*(i:ℤ)
  let f (i : ℕ) := if u i ∈ s then u i else u i+8*((K:ℤ)+1)
  have hi : ∀ i j : ℕ, i ≤ 2*K → j ≤ 2*K → f i = f j → i = j := by
    intro i j hi hj he
    unfold f u at he
    split_ifs at he <;> omega
  obtain ⟨i,hi,h⟩ := escape s f hs hi
  unfold f at h
  split_ifs at h with hc
  · exact (h hc).elim
  · exact ⟨u i,by unfold u; omega,by unfold u; omega,by unfold u; omega,hc,h⟩

end Cascade
end Erdos195
