import Erdos195.RunRare

/-!
# A moving time window, with no bound on its left endpoint

For a fixed step subtract the prefix of the first mark. A run can
be cut into pieces, but each extra boundary comes from the subtracted
prefix. The new problem therefore has cost at most twice as high.
-/

open Finset

namespace Erdos195.Runs

def During (p : Ranking) (A N : ℕ) (M : Finset ℤ) : Prop :=
  ∀ x ∈ M, A ≤ p x ∧ p x < A+N

variable {p : Ranking} {M S U : Finset ℤ} {d x v : ℤ} {K A N j : ℕ}

theorem difference (S U : Finset ℤ) (d : ℤ) :
    #(rim (S \ U) d) ≤ #(rim S d) + #(rim U d) := by
  let V := (rim U (-d)).image (fun x => x-d)
  have sub : rim (S \ U) d ⊆ rim S d ∪ V := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_rim.mp hx
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hx
    by_cases h : x+d ∈ S
    · have h' : x+d ∈ U := of_not_not fun h' => hx' (mem_sdiff.mpr ⟨h,h'⟩)
      exact mem_union_right _ (mem_image.mpr
        ⟨x+d,mem_rim.mpr ⟨h',by simpa using hu⟩,by omega⟩)
    · exact mem_union_left _ (mem_rim.mpr ⟨hs,h⟩)
  have hv : #V ≤ #(rim U d) := card_image_le.trans (rim_neg U d).le
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_left hv _)

theorem During.sub (ht : During p A N M) (hs : U ⊆ M) : During p A N U :=
  fun x hx => ht x (hs hx)

theorem During.size (hp : Function.Injective p) (ht : During p A N M) : #M ≤ N := by
  have hh : #M ≤ #(Ico A (A+N)) :=
    card_le_card_of_injOn p (fun x hx => mem_Ico.mpr (ht x hx)) hp.injOn
  rw [Nat.card_Ico] at hh
  omega

theorem During.gap (hp : Function.Injective p) (ht : During p A N M)
    (hx : x ∈ M) (hv : v ∈ M) (S : Finset ℤ) :
    #(past p S v \ past p S x) ≤ N := by
  apply During.size hp (A := A)
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  obtain ⟨hz1,hz2⟩ := mem_past.mp hz
  have he : p x < p z := lt_of_not_ge (fun h => hz' (mem_past.mpr ⟨hz1,h⟩))
  exact ⟨(ht x hx).1.trans he.le, hz2.trans_lt (ht v hv).2⟩

theorem fixed_window (hp : Function.Injective p) (h4 : FourFree p)
    (hd : d ≠ 0) (sub : M ⊆ S) (hm : ∀ w ∈ M, #(rim (past p S w) d) ≤ K)
    (ht : During p A N M) (hn : N ≤ 3^j) :
    #M ≤ 2*K*toll j (2*(2*K)+1)+1 := by
  rcases M.eq_empty_or_nonempty with h0 | he
  · simp [h0]
  obtain ⟨v,hv,hM,hU,hs⟩ := last_cut M S p sub he
  obtain ⟨u,hu,hlo⟩ := exists_min_image M p he
  let V := past p S v \ past p S u
  have sub' : M.erase u ⊆ V := by
    intro w hw
    obtain ⟨hne,hw⟩ := mem_erase.mp hw
    refine mem_sdiff.mpr ⟨hM hw,?_⟩
    intro h
    exact hne (hp (le_antisymm (mem_past.mp h).2 (hlo _ hw)))
  have new (w : ℤ) (hw : w ∈ M.erase u) : #(rim (past p V w) d) ≤ 2*K := by
    have hw' := mem_of_mem_erase hw
    have heq : past p V w = past p S w \ past p S u := by
      ext z
      simp only [mem_past,V,mem_sdiff]
      have := (mem_past.mp (hM hw')).2
      exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,
        fun h => ⟨⟨⟨h.1.1,h.1.2.trans this⟩,h.2⟩,h.1.2⟩⟩
    rw [heq,two_mul]
    exact (difference _ _ _).trans (Nat.add_le_add (hm w hw') (hm u hu))
  have hg := fixed hp h4 hd sub' new ((ht.gap hp hu hv S).trans hn)
  rw [card_erase_of_mem hu] at hg
  omega

end Erdos195.Runs
