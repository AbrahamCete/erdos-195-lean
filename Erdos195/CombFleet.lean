import Erdos195.CombTime

/-!
# At most six fresh sites, both directions, every remaining scale

Unlike a statement about one large scale of an asymptotic sequence,
the clock does not need to be rerun through the six sites first.
-/

namespace Erdos195.Comb

variable {p : Ranking} {T R N : ℕ}

theorem signed (h : History p T R) (a : Function.Injective p) (b : FourFree p) :
    ∃ S : Finset ℤ, S.card ≤ 6 ∧
      (∀ z ∈ S, -(4*(R:ℤ)) ≤ z ∧ z ≤ 4*(R:ℤ) ∧ T ≤ p z) ∧
      ∀ N, 9*R < N →
        (∃ z ∈ S, Witness p T R N z) ∧ (∃ z ∈ S, Witness (mirror p) T R N (-z)) := by
  obtain ⟨H,j,k,c⟩ := h.rim.cover.pack
  let S := H.image (back R)
  have f : ∀ i, i ≤ 8*R → i ∈ H → T ≤ p (back R i) :=
    fun i _ q => le_of_not_gt (k i q).2
  refine ⟨S,Finset.card_image_le.trans j,?_,?_⟩
  · intro z hz
    obtain ⟨i,l,e⟩ := Finset.mem_image.mp hz
    subst z
    have := (k i l).1
    exact ⟨by unfold back; omega, by unfold back; omega, f i this l⟩
  intro N v
  obtain ⟨i,_,l,d⟩ := witness h a b c f v
  refine ⟨⟨_, Finset.mem_image_of_mem _ l,d⟩,?_⟩
  have inv (i : ℕ) (u : i ≤ 8*R) : -back R i = back R (8*R-i) := by
    unfold back
    omega
  have r : Cover (fun i => mirror p (back R i) < T) (fun i => 8*R-i ∈ H) (8*R) := by
    intro m
    obtain ⟨u,t,g,w,z,z',e,e',o⟩ := c.reverse m
    exact ⟨u,t,g,w,z,by unfold mirror; rwa [inv _ (by omega)],
      by unfold mirror; rwa [inv _ (by omega)],e',o⟩
  have rev : Function.Injective (mirror p) :=
    fun _ _ e => neg_injective (a e)
  obtain ⟨u,t,g,w⟩ := witness h.mirror rev (mirror_free b) r
    (fun x hx tx => by unfold mirror; rw [inv x hx]; exact f _ (by omega) tx) v
  exact ⟨_,Finset.mem_image_of_mem _ g, by rwa [← inv _ t,neg_neg]⟩

end Erdos195.Comb
