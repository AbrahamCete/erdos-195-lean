import Erdos195.KeelClear

/-! # Linear many distinct strides with linear many disjoint copies at each -/

namespace Erdos195.Keel

open Erdos195.RayMerge Finset

variable {κ : Type} {K N D m : ℕ} {E F W : Finset ℕ}
    {A : Ray} {s : Bool} {C : ℕ → ℕ → κ}

private theorem elect {α β : Type} [Fintype β] [Nonempty β] {I : Finset α}
    {P : α → β → Prop} (h : ∀ i ∈ I, ∃ b, P i b) (hi : Fintype.card β*m ≤ I.card) :
    ∃ b, ∃ S ⊆ I, m ≤ S.card ∧ ∀ i ∈ S, P i b := by
  classical
  choose! f hf using h
  obtain ⟨b,_,hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := I) (t := (univ : Finset β)) (f := f) (n := m) (fun _ _ => mem_univ _)
    univ_nonempty (by rwa [card_univ])
  refine ⟨b,I.filter (fun i => f i=b),filter_subset ..,hc,?_⟩
  intro i hi'
  obtain ⟨u,v⟩ := mem_filter.mp hi'
  exact v ▸ hf i u

/-- A common frame and profile on all meshes in L. Each mesh comes
with its own rich set of simultaneous offsets. -/
def Banks (K N D m : ℕ) (A : Ray) (s : Bool) (C : ℕ → ℕ → κ) (E F W : Finset ℕ) :=
  ∃ a h : ℕ, ∃ t : Bool, ∃ c : κ, Frame K N a h ∧
    ∃ L ⊆ band N D, m ≤ L.card ∧ Set.InjOn (h*·) (L : Set ℕ) ∧
      ∀ d ∈ L, ∃ Z ⊆ range D, m ≤ Z.card ∧ ∀ z ∈ Z,
        let x := first a d z
        let y := other a h d z
        Lane K N d z x y ∧ x+y+1=h*d ∧ Trace A s t C c x y ∧ Clear E F W x y

theorem covers.banks [Fintype κ] (f : covers K N) (hn : 0 < N)
    (ha : Function.Injective A) (ca : RayMerge.Clean A) (s : Bool) (C : ℕ → ℕ → κ)
    (hm : 0 < m)
    (e : Fintype.card (Token N κ)*m + (E.card+F.card) ≤ D)
    (w : Fintype.card (Token N κ)*m + W.card ≤ D) :
    Banks K N D m A s C E F W := by
  classical
  let : Nonempty κ := ⟨C 0 0⟩
  have localize (d) (hd : d ∈ clearSteps W N D) :
      ∃ b : Token N κ, ∃ Z ⊆ clearSites E F D d, m ≤ Z.card ∧
        ∀ z ∈ Z, Fits K A s C d z b := by
    refine elect (fun z hz => f.fits ha ca s C (clearSites.lt hn (mem_filter.mp hd).1 hz)) ?_
    have := clearSites.size E F D d
    omega
  have size : Fintype.card (Token N κ)*m ≤ #(clearSteps W N D) := by
    have := clearSteps.size W N D
    omega
  obtain ⟨b,L,sub,sz,g⟩ := elect localize size
  obtain ⟨d,hd⟩ := card_pos.mp (hm.trans_le sz)
  obtain ⟨Z,_,hz,r⟩ := g d hd
  obtain ⟨z,hz'⟩ := card_pos.mp (hm.trans_le hz)
  have q := (r z hz').1
  refine ⟨_,_,b.2.2.1,b.2.2.2,q,L,fun i hi => (mem_filter.mp (sub hi)).1,sz,
    fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left (mem_Icc.mp q.step).1 eq,?_⟩
  intro i hi
  obtain ⟨V,hv,u,v⟩ := g i hi
  refine ⟨V,hv.trans sdiff_subset,u,?_⟩
  intro j hj
  have hj' := hv hj
  have lt := clearSites.lt hn (mem_filter.mp (sub hi)).1 hj'
  exact ⟨q.lane lt,(q.bounds lt).2.2.1,(v j hj).2,q.clear (sub hi) hj'⟩

end Erdos195.Keel
