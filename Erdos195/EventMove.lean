import Erdos195.EventSums
import Erdos195.Climb

/-!
# Ordered translation events

Each threshold t copies all earlier points in W by a displacement σ*g(t).
The copies have to be present in W before the next threshold, but they
may already have been present before t. No assumption of fresh copies.
-/

open Finset

namespace Erdos195.Event

open Runs

def Moves (p : Ranking) (W H : Finset ℤ) (σ : ℤ) (g : ℤ → ℤ) : Prop :=
  ∀ t ∈ H, ∀ x ∈ W, p x < p t →
    x+σ*g t ∈ W ∧ ∀ u ∈ H, p t < p u → p (x+σ*g t) < p u

variable {p : Ranking} {W H J A E : Finset ℤ} {σ x d : ℤ} {g : ℤ → ℤ}

/-- Only an increasing four whose second point has reached at least
one event can ever be used in the level argument. -/
def Valid (p : Ranking) (W H : Finset ℤ) : Prop :=
  ∀ t ∈ H, ∀ a b, a ∈ W → b ∈ W → 2*b-a ∈ W → 3*b-2*a ∈ W →
    p t ≤ p b → p a < p b → p b < p (2*b-a) → p (2*b-a) < p (3*b-2*a) → False

theorem Valid.sub (h : Valid p W H) (hw : E ⊆ W) (hh : J ⊆ H) :
    Valid p E J :=
  fun t ht a b ha hb hc hd => h t (hh ht) a b (hw ha) (hw hb) (hw hc) (hw hd)

theorem Valid.of_free (h4 : FourFree p) : Valid p W H :=
  fun _ _ a b _ _ _ _ _ => h4 a b

theorem Valid.of_local (h4 : Climb.Clean p W) : Valid p W H :=
  fun _ _ a b ha hb hc hd _ => h4 a b ha hb hc hd

theorem Moves.restrict (h : Moves p W H σ g) (sub : J ⊆ H) :
    Moves p W J σ g := by
  intro t ht x hx he
  obtain ⟨h1,h2⟩ := h t (sub ht) x hx he
  exact ⟨h1,fun u hu => h2 u (sub hu)⟩

theorem Moves.copy (h : Moves p W H σ g) (hp : Function.Injective p)
    (hx : x ∈ W) (he : ∀ t ∈ H, p x < p t) (ha : A ⊆ H) :
    x+σ*(∑ t ∈ A, g t) ∈ W ∧
    ∀ u ∈ H, (∀ t ∈ A, p t < p u) → p (x+σ*(∑ t ∈ A, g t)) < p u := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h0 | h0
    · simpa [h0,hx] using he
    obtain ⟨t,ht,htop⟩ := exists_max_image A p h0
    obtain ⟨hm,hu⟩ := ih (A.erase t) (erase_ssubset ht) ((erase_subset _ _).trans ha)
    have hl := hu t (ha ht) (by
      intro v hv
      obtain ⟨hne,hv⟩ := mem_erase.mp hv
      exact lt_of_le_of_ne (htop v hv) (hp.ne hne))
    obtain ⟨h1,h2⟩ := h t (ha ht) _ hm hl
    rw [← sum_erase_add _ _ ht,mul_add,← add_assoc]
    exact ⟨h1,fun u hu hh => h2 u hu (hh t ht)⟩

theorem Moves.pay (h : Moves p W H σ g) (hp : Function.Injective p)
    (hs : σ ≠ 0) (hg : ∀ t ∈ H, 0 < g t) (hx : x ∈ W)
    (he : ∀ t ∈ H, p x < p t) (hend : ∀ y ∈ E, σ*y ≤ σ*x) :
    #(sums H g) ≤ #(W \ E)+1 := by
  have hh : #(sums H g) ≤ #(insert x (W \ E)) := by
    apply card_le_card_of_injOn (fun a => x+σ*a)
    · intro a ha
      obtain ⟨A,hA,rfl⟩ := mem_sums.mp ha
      rcases A.eq_empty_or_nonempty with h0 | h0
      · simp [h0]
      have hsum : 0 < ∑ t ∈ A, g t := sum_pos (fun t ht => hg t (hA ht)) h0
      have hh := mul_pos (mul_self_pos.mpr hs) hsum
      apply mem_insert_of_mem
      refine mem_sdiff.mpr ⟨(h.copy hp hx he hA).1,?_⟩
      intro hh'
      have := hend _ hh'
      linarith
    · intro a _ b _ heq
      exact mul_left_cancel₀ hs (add_left_cancel heq)
  exact hh.trans (card_insert_le _ _)

/-- The number of completed thresholds, including the current threshold. -/
def level (p : Ranking) (H : Finset ℤ) : Ranking :=
  fun x => #(past p H x)

theorem level_free (h4 : Valid p W H) : Climb.Clean (level p H) W := by
  have mono {x y : ℤ} (h : level p H x < level p H y) : p x < p y := by
    by_contra! h'
    have sub : past p H y ⊆ past p H x :=
      fun z hz => mem_past.mpr ⟨(mem_past.mp hz).1,(mem_past.mp hz).2.trans h'⟩
    exact h.not_ge (card_le_card sub)
  intro a b ha hb hc hd h1 h2 h3
  have hh : 0 < #(past p H b) := (Nat.zero_le _).trans_lt h1
  obtain ⟨t,ht⟩ := card_pos.mp hh
  obtain ⟨ht1,ht2⟩ := mem_past.mp ht
  exact h4 t ht1 a b ha hb hc hd ht2 (mono h1) (mono h2) (mono h3)

theorem Moves.unit (h : Moves p W H σ g) (hp : Function.Injective p)
    (hd : ∀ t ∈ H, σ*g t = d) (hx : x ∈ W) :
    level p H (x+d) ≤ level p H x+1 := by
  let D := past p H (x+d) \ past p H x
  have info {t : ℤ} (ht : t ∈ D) : t ∈ H ∧ p x < p t ∧ p t ≤ p (x+d) := by
    obtain ⟨ht1,ht2⟩ := mem_sdiff.mp ht
    obtain ⟨ht1,ht3⟩ := mem_past.mp ht1
    exact ⟨ht1,lt_of_not_ge (fun hh => ht2 (mem_past.mpr ⟨ht1,hh⟩)),ht3⟩
  have bad {a b : ℤ} (ha : a ∈ D) (hb : b ∈ D) (he : p a < p b) : False := by
    obtain ⟨ha',h1,_⟩ := info ha
    obtain ⟨hb',_,h2⟩ := info hb
    have hh := (h a ha' x hx h1).2 b hb' he
    rw [hd a ha'] at hh
    exact hh.not_ge h2
  have hh : #D ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact hp (le_antisymm (le_of_not_gt (bad hb ha)) (le_of_not_gt (bad ha hb)))
  have sub : past p H (x+d) ⊆ past p H x ∪ D := by
    intro t ht
    by_cases h : t ∈ past p H x
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ht,h⟩)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_left hh _)

end Erdos195.Event
