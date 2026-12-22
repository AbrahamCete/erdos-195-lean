import Erdos195.KiteRose

/-! # Far points in one ray against an entire opposing prefix -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {s t X Y : Finset ℕ} {k n x : ℕ}

structure Top (f : ℕ → ℕ) (s X : Finset ℕ) (k : ℕ) : Prop where
  sub : X ⊆ s
  card : #X = k
  bound : ∀ i ∈ X, ∀ j ∈ s, j ∉ X → f j ≤ f i

theorem top (f : ℕ → ℕ) (h : k ≤ #s) : ∃ X, Top f s X k := by
  induction k generalizing s with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ k ih =>
    obtain ⟨x,l,m⟩ := s.exists_max_image f (card_pos.mp (by omega))
    have := card_erase_of_mem l
    obtain ⟨X,p⟩ := ih (s:=s.erase x) (by omega)
    have g : x ∉ X := fun e => (mem_erase.mp (p.sub e)).1 rfl
    refine ⟨insert x X,insert_subset l (p.sub.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem g,p.card]
    intro i a j b c
    have d : j ≠ x := fun v => c (mem_insert.mpr (Or.inl v))
    rcases mem_insert.mp a with rfl|e
    · exact m _ b
    exact p.bound _ e _ (mem_erase.mpr ⟨d,b⟩) (fun f => c (mem_insert_of_mem f))

def Rim (s t X : Finset ℕ) (k : ℕ) :=
  Top id s X k ∧ ∃ Y, Top id t Y k ∧ ∀ x ∈ X, ∀ y ∈ t, y ∉ Y → y < x

theorem rim (u : k ≤ #s) (v : k ≤ #t) (d : 0 < k) :
    (∃ X, Rim s t X k) ∨ ∃ Y, Rim t s Y k := by
  obtain ⟨X,a⟩ := top id u
  obtain ⟨Y,b⟩ := top id v
  obtain ⟨i,e,p⟩ := X.exists_min_image id (card_pos.mp (a.card.symm ▸ d))
  obtain ⟨j,f,q⟩ := Y.exists_min_image id (card_pos.mp (b.card.symm ▸ d))
  rcases le_total j i with w|w
  · left
    refine ⟨X,a,Y,b,fun x l y r h => ?_⟩
    have z : y ≠ j := by rintro rfl;exact h f
    exact lt_of_lt_of_le (lt_of_le_of_ne (b.bound _ f _ r h) z) (le_trans w (p x l))
  right
  refine ⟨Y,b,X,a,fun x l y r h => ?_⟩
  have z : y ≠ i := by rintro rfl;exact h e
  exact lt_of_lt_of_le (lt_of_le_of_ne (a.bound _ e _ r h) z) (le_trans w (q x l))

def Oriented (R : ℕ → ℕ → Prop) (b : Bool) (x y : ℕ) :=
  if b then R x y else ¬ R x y

theorem turn {A B : Ray} {R : ℕ → ℕ → Prop} (p : RayMerge.Path A B R)
    (u : 2*k ≤ #s) (v : 2*n ≤ #t) (d : 0 < k) :
    ∃ (X Y : Finset ℕ) (b : Bool), X ⊆ s ∧ Y ⊆ t ∧ #X = k ∧ #Y = n ∧
      ∀ x ∈ X, ∀ y ∈ Y, Oriented R b x y := by
  classical
  obtain ⟨U,a⟩ := top A (show k ≤ #s by omega)
  obtain ⟨i,e,w⟩ := U.exists_min_image A (card_pos.mp (a.card.symm ▸ d))
  have g : #{y ∈ t | R i y} + #{y ∈ t | ¬ R i y} = #t := card_filter_add_card_filter_not _
  by_cases f : n ≤ #{y ∈ t | ¬ R i y}
  · obtain ⟨Y,r⟩ := top id f
    refine ⟨U,Y,false,a.sub,r.sub.trans (filter_subset _ _),a.card,r.card,?_⟩
    exact fun x k y l h => (mem_filter.mp (r.sub l)).2 (p.mono h (w x k) le_rfl)
  obtain ⟨Y,r⟩ := top id (show n ≤ #{y ∈ t | R i y} by omega)
  have := card_sdiff_add_card_eq_card a.sub
  have := a.card
  obtain ⟨X,o⟩ := top id (show k ≤ #(s \ U) by omega)
  refine ⟨X,Y,true,o.sub.trans sdiff_subset,r.sub.trans (filter_subset _ _),o.card,r.card,?_⟩
  intro x l y j
  obtain ⟨h,k⟩ := mem_sdiff.mp (o.sub l)
  exact p.mono (mem_filter.mp (r.sub j)).2 (a.bound i e x h k) le_rfl

end Erdos195.Wharf
