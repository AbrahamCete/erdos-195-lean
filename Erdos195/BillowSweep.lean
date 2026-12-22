import Erdos195.BillowShot

/-!
# Mixed-step packing with a vertex cover certificate

Retain all the disjoint shots before passing to a single step.
The cover pays for every shot in the permitted family, including
those hit by the adversary's deletion set E.
-/

namespace Erdos195.Billow

open Finset

variable {X z L : ℕ} {D E : Finset ℕ} {w : ℕ → ℕ} {S : Finset (ℕ × ℕ)}

def target (e : ℕ × ℕ) := marked e.1 e.2

structure Volley (w : ℕ → ℕ) (X z L : ℕ) (D E : Finset ℕ) (S : Finset (ℕ × ℕ)) :
    Prop where
  steps : ∀ e ∈ S, e.2 ∈ D
  fires : ∀ e ∈ S, Shot w X z L e.1 e.2
  clear : ∀ e ∈ S, Disjoint (target e) E
  separate : (S : Set (ℕ × ℕ)).PairwiseDisjoint target

def Cover (w : ℕ → ℕ) (X z L : ℕ) (D V : Finset ℕ) :=
  ∀ d ∈ D, ∀ u, Shot w X z L u d → ∃ v ∈ marked u d, v ∈ V

theorem target_size (e : ℕ × ℕ) : (target e).card ≤ 3 := by
  apply le_trans (card_insert_le _ _)
  have := card_insert_le (e.1+e.2) ({e.1+2*e.2} : Finset ℕ)
  simpa only [card_singleton] using Nat.add_le_add_right this 1

theorem total {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β} {R : ℕ}
    (h : ∀ i ∈ s, (t i).card ≤ R) : (s.biUnion t).card ≤ R*s.card := by
  calc
    _ ≤ ∑ i ∈ s, (t i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ s, R := sum_le_sum h
    _ = _ := by simp [Nat.mul_comm]

theorem sweep (w : ℕ → ℕ) (X z L : ℕ) (D E : Finset ℕ) :
    ∃ S, Volley w X z L D E S ∧ ∃ V, Cover w X z L D V ∧ V.card ≤ E.card + 3*S.card := by
  classical
  let pool := ((Icc X (10*X)) ×ˢ D).powerset.filter (Volley w X z L D E)
  have ne : pool.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    exact ⟨by simp,by simp,by simp,by simp⟩
  obtain ⟨S,hS⟩ := Finset.exists_maximal ne
  obtain ⟨sub,ok⟩ := mem_filter.mp hS.prop
  refine ⟨S,ok,E ∪ S.biUnion target,?_,(card_union_le _ _).trans
    (Nat.add_le_add_left (total fun e _ => target_size e) _)⟩
  intro d hd u shot
  by_contra! no
  have none : Disjoint (target (u,d)) E :=
    disjoint_left.mpr fun _ hv he => no _ hv (mem_union_left _ he)
  have diff : ∀ e ∈ S, Disjoint (target (u,d)) (target e) := by
    intro e he
    exact disjoint_left.mpr fun v hv hve =>
      no v hv (mem_union_right _ (mem_biUnion.mpr ⟨e,he,hve⟩))
  have pos := shot.2.2.2 u (by simp [marked])
  have ins : insert (u,d) S ∈ pool := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset (mem_product.mpr
      ⟨mem_Icc.mpr ⟨pos.1,pos.2.1⟩,hd⟩) (mem_powerset.mp sub)),?_⟩
    constructor
    · intro e he
      rcases mem_insert.mp he with rfl|hs
      · exact hd
      · exact ok.steps _ hs
    · intro e he
      rcases mem_insert.mp he with rfl|hs
      · exact shot
      · exact ok.fires _ hs
    · intro e he
      rcases mem_insert.mp he with rfl|hs
      · exact none
      · exact ok.clear _ hs
    · rw [coe_insert,Set.pairwiseDisjoint_insert]
      exact ⟨ok.separate,fun e he _ => diff e he⟩
  have mem : (u,d) ∈ S := hS.le_of_ge ins (subset_insert _ _) (mem_insert_self _ _)
  have site : u ∈ target (u,d) := by simp [target,marked]
  exact disjoint_left.mp (diff _ mem) site site


structure Pack (w : ℕ → ℕ) (X z L d : ℕ) (E U : Finset ℕ) : Prop where
  fires : ∀ u ∈ U, Shot w X z L u d
  clear : ∀ u ∈ U, Disjoint (marked u d) E
  separate : (U : Set ℕ).PairwiseDisjoint (fun u => marked u d)

/-- Keep a large disjoint subfamily at exactly one step. -/
theorem Volley.extract (v : Volley w X z L D E S) (ne : D.Nonempty) :
    ∃ d ∈ D, ∃ U, Pack w X z L d E U ∧ S.card ≤ D.card * U.card := by
  let row := fun d : ℕ => S.filter fun e => e.2 = d
  obtain ⟨d,hd,best⟩ := D.exists_max_image (fun d => (row d).card) ne
  let U := (row d).image Prod.fst
  have good (u : ℕ) (hu : u ∈ U) : (u,d) ∈ S := by
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hu
    obtain ⟨hxy,he⟩ := mem_filter.mp h
    change y = d at he
    exact he ▸ hxy
  refine ⟨d,hd,U,⟨fun u hu => v.fires _ (good u hu),fun u hu => v.clear _ (good u hu),?_⟩,?_⟩
  · intro u hu y hy e
    exact v.separate (good u hu) (good y hy) fun g => e (congrArg Prod.fst g)
  · rw [Nat.mul_comm]
    apply card_le_mul_card_image_of_maps_to (f := Prod.snd) v.steps
    intro b hb
    apply le_trans (best b hb)
    apply le_of_eq
    symm
    apply card_image_of_injOn
    intro i hi j hj eq
    exact Prod.ext eq ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

end Erdos195.Billow
