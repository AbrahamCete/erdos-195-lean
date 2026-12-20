import Erdos195.Approach

/-! # Exact criterion for a four-free completion with a triple-free tail -/

namespace Erdos195

/-- An old ordered pair requires the unvisited y to precede the unvisited x. -/
def Demand (p : Ranking) (n : ℕ) (x y : ℤ) : Prop :=
  p (3*x-2*y) < p (2*x-y) ∧ p (2*x-y) < n ∧ n ≤ p x ∧ n ≤ p y

def SwapTest (p : Ranking) (n : ℕ) (e : Preference) : Prop :=
  Closed p n ∧ ∀ x y, Demand p n x y → ¬ Demand p n y x ∧
    (code e x < code e y → Neighbours e x y ∧ p (2*y-x) < n)

def TripleCompletion (p : Ranking) (n : ℕ) : Prop :=
  ∃ R, Completion p n R ∧ TripleFreeTail p n R

variable {p : Ranking} {n : ℕ} {R : RelationZ} {e : Preference} {x y : ℤ}

theorem Demand.ne (h : Demand p n x y) : x ≠ y := by
  intro he
  exact h.1.ne (congrArg p (by omega))

theorem Completion.demands (h : Completion p n R) (he : Demand p n x y) :
    R y x := by
  have hn := he.ne
  obtain ⟨hab,hb,hx,_⟩ := he
  have ht := h.free _ _ (h.agree _ _ (hab.trans hb) hab)
  rw [show 2*(2*x-y)-(3*x-2*y) = x by ring,
      show 3*(2*x-y)-2*(3*x-2*y) = y by ring] at ht
  exact (h.flip hn).mpr (ht (h.agree _ _ hb (hb.trans_le hx)))

theorem TripleCompletion.test (h : TripleCompletion p n) (hp : Function.Injective p) :
    ∃ e, SwapTest p n e := by
  obtain ⟨R,hc,ht⟩ := h
  obtain ⟨e,he⟩ := ht.approach hp
  refine ⟨e,hc.closed hp,?_⟩
  intro x y hd
  have hr := hc.demands hd
  obtain ⟨_,_,hx,hy⟩ := hd
  exact ⟨fun h => hc.asymm hr (hc.demands h),
    fun h => ⟨he.neighbours hc.toLine hx hy h hr,he.hole ht hx hy h hr⟩⟩

/-- A general splicing lemma: the only two tests beyond tail triple
avoidance are closure and reversal of all outstanding demands. -/
theorem finish_of_demands (hp : Function.Injective p) (hc : Closed p n)
    (ht : TripleFreeTail p n R) (hr : ∀ x y, Demand p n x y → R y x) :
    TripleCompletion p n := by
  let L : RelationZ := fun x y =>
    (p x < n ∧ p x < p y) ∨ (n ≤ p x ∧ n ≤ p y ∧ R x y)
  have hl : Line L := by
    constructor
    · rintro a b (⟨ha,h⟩ | ⟨ha,hb,h⟩) (⟨hb',h'⟩ | ⟨hb',ha',h'⟩) <;>
        first | omega | exact ht.asymm h h'
    · rintro a b c (⟨ha,h⟩ | ⟨ha,hb,h⟩) (⟨hb',h'⟩ | ⟨hb',hc',h'⟩)
      · exact Or.inl ⟨ha,h.trans h'⟩
      · exact Or.inl ⟨ha,ha.trans_le hc'⟩
      · omega
      · exact Or.inr ⟨ha,hc',ht.trans h h'⟩
    · intro a b hne
      by_cases h : n ≤ p a ∧ n ≤ p b
      · rcases ht.total hne with hab | hba
        · exact Or.inl (Or.inr ⟨h.1,h.2,hab⟩)
        · exact Or.inr (Or.inr ⟨h.2,h.1,hba⟩)
      · have := hp.ne hne
        rcases lt_or_ge (p a) (p b) with hab | hab
        · exact Or.inl (Or.inl ⟨by omega,hab⟩)
        · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  have hnew {a b} (ha : n ≤ p a) (hab : L a b) : n ≤ p b ∧ R a b :=
    (hab.resolve_left (fun h => not_lt_of_ge ha h.1)).2
  have htail : TripleFreeTail p n L :=
    ⟨hl,fun _ _ ha hb hc' hab hbc => ht.free _ _ ha hb hc'
      (hnew ha hab).2 (hnew hb hbc).2⟩
  refine ⟨L,⟨hl,fun _ _ ha hab => Or.inl ⟨ha,hab⟩,?_⟩,htail⟩
  intro a b hab hbc hcd
  by_cases hb : n ≤ p b
  · have hc' := (hnew hb hbc).1
    have hd := (hnew hc' hcd).1
    have h := htail.free _ _ hb hc'
    rw [show 2*(2*b-a)-b = 3*b-2*a by ring] at h
    exact h hd hbc hcd
  have hab' := (hab.resolve_right (fun h => hb h.2.1)).2
  have hbc' := (hbc.resolve_right (fun h => hb h.1)).2
  rcases hcd with ⟨hc',hcd'⟩ | ⟨hc',hd,hcd'⟩
  · exact lt_asymm hcd' (hc _ _ hab' hbc' hc')
  · apply ht.asymm hcd' (hr _ _ ?_)
    unfold Demand
    rw [show 3*(2*b-a)-2*(3*b-2*a) = a by ring,
        show 2*(2*b-a)-(3*b-2*a) = b by ring]
    exact ⟨hab',lt_of_not_ge hb,hc',hd⟩

theorem SwapTest.finish (h : SwapTest p n e) (hp : Function.Injective p) :
    TripleCompletion p n := by
  let S : RelationZ := fun x y => Demand p n x y ∧ code e x < code e y
  have ht : TripleFreeTail p n (Reorder e S) := by
    refine ⟨reorder_line (fun x y hs => ((h.2 x y hs.1).2 hs.2).1),?_⟩
    intro a b ha _ hc hab hbc
    have h₁ := hab.resolve_right (by
      intro hs
      -- The third point after the reversed pair is its old predecessor.
      have := hs.1.2.1
      omega)
    have h₂ := hbc.resolve_right (by
      intro hs
      have hh := ((h.2 _ _ hs.1).2 hs.2).2
      rw [show 2*b-(2*b-a) = a by ring] at hh
      omega)
    exact binary_no_three h₁.1 h₂.1
  apply finish_of_demands hp h.1 ht
  intro x y hd
  rcases lt_or_gt_of_ne ((code_injective e).ne hd.ne) with he | he
  · exact Or.inr ⟨hd,he⟩
  · exact Or.inl ⟨he,fun hs => (h.2 _ _ hd).1 hs.1⟩

/-- Exact generalization of the binary criterion. Only the swaps required
by exposed pairs are needed. -/
theorem triple_completion_iff (hp : Function.Injective p) :
    TripleCompletion p n ↔ ∃ e, SwapTest p n e :=
  ⟨fun h => h.test hp,fun ⟨_,h⟩ => h.finish hp⟩

end Erdos195
