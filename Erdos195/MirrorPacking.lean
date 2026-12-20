import Erdos195.MirrorHit

/-!
# Unconditional linear packing of disjoint ordered triples

This conclusion involves *all* permutations of the integers, without
the unproved existence assumption of a four-free one.
-/

open Finset

namespace Erdos195.Mirror

def Triple (p : Ranking) (O N : ℕ) (T : Finset ℤ) : Prop :=
  ∃ a b : ℤ, O ≤ p b ∧ p b < O+N ∧ p a < p b ∧ p b < p (2*b-a) ∧
    T = {a,b,2*b-a}

variable {f : ℕ ≃ ℤ} {R : Finset ℤ} {O N n : ℕ}

theorem avoids_of_not_hits {p : Ranking} (hn' : ¬ Hits p O N R) :
    ∃ T : Finset ℤ, Triple p O N T ∧ Disjoint T R := by
  unfold Hits at hn'
  push Not at hn'
  obtain ⟨a,b,h1,h2,h3,h4,ha,hb,hc⟩ := hn'
  refine ⟨{a,b,2*b-a},⟨a,b,h1,h2,h3,h4,rfl⟩,disjoint_left.mpr ?_⟩
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

theorem greedy {p : Ranking}
    (hr : ∀ Z : Finset ℤ, Hits p O N Z → #R+3*n < #Z) :
    ∃ S : Finset (Finset ℤ), #S = n+1 ∧ (↑S : Set (Finset ℤ)).PairwiseDisjoint id ∧
      ∀ T ∈ S, Triple p O N T ∧ Disjoint T R := by
  induction n generalizing R with
  | zero =>
    obtain ⟨T,ht,hd⟩ := avoids_of_not_hits (p := p) (O := O) (N := N) (R := R)
      (fun h => by have := hr R h;omega)
    refine ⟨{T},by simp,?_,?_⟩
    · simp
    · simpa only [mem_singleton,forall_eq] using And.intro ht hd
  | succ n ih =>
    obtain ⟨T,ht,hd⟩ := avoids_of_not_hits (p := p) (O := O) (N := N) (R := R)
      (fun h => by have := hr R h;omega)
    have hc : #T ≤ 3 := by
      obtain ⟨a,b,_,_,_,_,rfl⟩ := ht
      exact card_le_three
    have nonempty : T.Nonempty := by
      obtain ⟨a,b,_,_,_,_,rfl⟩ := ht
      exact ⟨a,mem_insert_self _ _⟩
    have hr' : ∀ Z : Finset ℤ, Hits p O N Z → #(R ∪ T)+3*n < #Z := by
      intro Z hZ
      have := hr Z hZ
      have := card_union_le R T
      omega
    obtain ⟨S,hs,hp,hh⟩ := ih hr'
    have hdis (U : Finset ℤ) (hu : U ∈ S) : Disjoint T U :=
      (disjoint_union_right.mp (hh U hu).2).2.symm
    have hne : T ∉ S := by
      intro hx
      obtain ⟨x,hx'⟩ := nonempty
      exact disjoint_left.mp (hdis T hx) hx' hx'
    refine ⟨insert T S,by rw [card_insert_of_notMem hne,hs],?_,?_⟩
    · rw [coe_insert]
      exact hp.insert (fun U hu _ => hdis U hu)
    · intro U hu
      rcases mem_insert.mp hu with rfl | he
      · exact ⟨ht,hd⟩
      · exact ⟨(hh U he).1,(disjoint_union_right.mp (hh U he).2).1⟩

theorem avoids (f : ℕ ≃ ℤ) (O : ℕ) (hn : 9^24 ≤ N) (hr : 9^24*#R ≤ N) :
    ∃ T : Finset ℤ, Triple f.symm O N T ∧ Disjoint T R := by
  exact avoids_of_not_hits (fun h => hr.not_gt (h.price hn))

theorem pack_away (f : ℕ ≃ ℤ) (O : ℕ) (hn : 9^24 ≤ N)
    (hr : 9^24*(#R+3*n) ≤ N) :
    ∃ S : Finset (Finset ℤ), #S = n+1 ∧ (↑S : Set (Finset ℤ)).PairwiseDisjoint id ∧
      ∀ T ∈ S, Triple f.symm O N T ∧ Disjoint T R := by
  apply greedy
  intro Z hZ
  have := hZ.price hn
  omega

/-- At least 1 + floor(N/(3·9^24)) pairwise vertex-disjoint ordered
triples, with every centre in the given window. There is no upper
bound on the times of their final points. -/
theorem packing (f : ℕ ≃ ℤ) (O : ℕ) (hn : 9^24 ≤ N) :
    ∃ S : Finset (Finset ℤ), #S = N/(3*9^24)+1 ∧
      (↑S : Set (Finset ℤ)).PairwiseDisjoint id ∧
      ∀ T ∈ S, Triple f.symm O N T := by
  have hr : 9^24*(#(∅ : Finset ℤ)+3*(N/(3*9^24))) ≤ N := by
    rw [card_empty,zero_add,← mul_assoc,mul_comm (9^24)]
    exact Nat.mul_div_le _ _
  obtain ⟨S,hs,hp,hh⟩ := pack_away f O hn hr
  exact ⟨S,hs,hp,fun T ht => (hh T ht).1⟩

end Erdos195.Mirror
