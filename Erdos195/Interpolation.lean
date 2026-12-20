import Erdos195.Probe
import Erdos195.Swaps

/-!
# Local-to-global interpolation of clean orders on punctured intervals

All endpoints compared in a fixed core can be kept when passing to an
infinite clean order. For the completion test only demanded comparisons
need to be kept, which requires less padding.
-/

namespace Erdos195

variable {p : Ranking} {n : ℕ} {R : RelationZ} {e : Preference} {B x y : ℤ}

namespace Probes

theorem neighbours (ha : Probes p n R e B) (hl : Line R)
    (hx : InBox (-B) B x) (hy : InBox (-B) B y) (hx' : n ≤ p x) (hy' : n ≤ p y)
    (he : code e x < code e y) (hr : R y x) : Neighbours e x y := by
  refine ⟨he,?_⟩
  intro z hxz hzy
  obtain ⟨Z,_,_,hp⟩ := ha z
  exact lt_asymm hzy ((hp y hy hy' (fun h => hzy.ne (congrArg (code e) h.symm))).mp
    (hl.trans hr ((hp x hx hx' (fun h => hxz.ne (congrArg (code e) h))).mpr hxz)))

theorem holes (ha : Probes p n R e B) (ht : CleanOn p n R (-B) (17*B))
    (hx : InBox (-B) B x) (hy : InBox (-B) B y) (hu : InBox (-B) B (2*x-y))
    (hv : InBox (-B) B (2*y-x)) (hx' : n ≤ p x) (hy' : n ≤ p y)
    (he : code e x < code e y) (hr : R y x) : p (2*x-y) < n ∧ p (2*y-x) < n := by
  have hn := ha.neighbours ht.toLine hx hy hx' hy' he hr
  have hne : x ≠ y := fun h => he.ne (congrArg (code e) h)
  have big (a : ℤ) (hh : InBox (-B) B a) : InBox (-B) (17*B) a := by
    unfold InBox at *
    omega
  constructor
  · by_contra! hz
    have hr' : R (2*x-y) x :=
      (ht.flip (by omega)).mpr (ht.free y x (big _ hy) (big _ hx) (big _ hu) hy' hx' hz hr)
    have he' : code e x < code e (2*x-y) := by
      refine lt_of_le_of_ne (le_of_not_gt (fun h => ?_)) ((code_injective e).ne (by omega))
      apply binary_no_three h
      rw [show 2*x-(2*x-y) = y by ring]
      exact he
    have hn' := ha.neighbours ht.toLine hx hu hx' hz he' hr'
    rcases lt_or_gt_of_ne ((code_injective e).ne (by omega : y ≠ 2*x-y)) with h | h
    · exact hn'.2 _ he h
    · exact hn.2 _ he' h
  · by_contra! hz
    have hr' : R y (2*y-x) := (ht.flip (by omega)).mpr (by
      intro hz'
      have h := ht.free (2*y-x) y (big _ hv) (big _ hy)
      rw [show 2*y-(2*y-x) = x by ring] at h
      exact h (big _ hx) hz hy' hx' hz' hr)
    have he' : code e (2*y-x) < code e y :=
      lt_of_le_of_ne (le_of_not_gt (binary_no_three he))
        ((code_injective e).ne (by omega))
    have hn' := ha.neighbours ht.toLine hv hy hz hy' he' hr'
    rcases lt_or_gt_of_ne ((code_injective e).ne (by omega : x ≠ 2*y-x)) with h | h
    · exact hn.2 _ h he'
    · exact hn'.2 _ h he

end Probes

/-- All current comparisons whose two outer neighbours lie in the core
can be preserved in a global clean order. -/
theorem CleanOn.interpolate (ht : CleanOn p n R (-B) (17*B))
    (hB : 0 < B) (hb : BoundedCut p n B) :
    ∃ S, TripleFreeTail p n S ∧ ∀ x y, InBox (-B) B x → InBox (-B) B y →
      InBox (-B) B (2*x-y) → InBox (-B) B (2*y-x) →
      n ≤ p x → n ≤ p y → R x y → S x y := by
  obtain ⟨e,he⟩ := ht.probes hB hb
  let I : RelationZ := fun x y => InBox (-B) B x ∧ InBox (-B) B y ∧
    InBox (-B) B (2*x-y) ∧ InBox (-B) B (2*y-x) ∧
    n ≤ p x ∧ n ≤ p y ∧ code e x < code e y ∧ R y x
  have neighbour (x y : ℤ) (hi : I x y) : Neighbours e x y := by
    obtain ⟨hx,hy,_,_,hx',hy',hc,hr⟩ := hi
    exact he.neighbours ht.toLine hx hy hx' hy' hc hr
  have hole (x y : ℤ) (hi : I x y) : p (2*x-y) < n ∧ p (2*y-x) < n := by
    obtain ⟨hx,hy,hu,hv,hx',hy',hc,hr⟩ := hi
    exact he.holes ht hx hy hu hv hx' hy' hc hr
  refine ⟨Reorder e I,⟨reorder_line neighbour,?_⟩,?_⟩
  · intro a b ha _ hc hab hbc
    have h₁ := hab.resolve_right (fun hs => not_lt_of_ge hc (hole _ _ hs).1)
    have h₂ := hbc.resolve_right (by
      intro hs
      have hh := (hole _ _ hs).2
      rw [show 2*b-(2*b-a) = a by ring] at hh
      omega)
    exact binary_no_three h₁.1 h₂.1
  · intro a b ha hb' hu hv ha' hb'' hr
    have hn : a ≠ b := by
      rintro rfl
      exact ht.asymm hr hr
    rcases lt_or_gt_of_ne ((code_injective e).ne hn) with hl | hl
    · exact Or.inl ⟨hl,fun hi => ht.asymm hr hi.2.2.2.2.2.2.2⟩
    · exact Or.inr ⟨hb',ha,hv,hu,hb'',ha',hl,hr⟩

/-- If the holes are in [-B,B], checking a clean order up to 51B on
one side and 3B on the other suffices to keep the whole core. -/
theorem local_interpolation (hB : 0 < B) (hb : BoundedCut p n B)
    (ht : CleanOn p n R (-(3*B)) (51*B)) :
    ∃ S, TripleFreeTail p n S ∧ ∀ x y, InBox (-B) B x → InBox (-B) B y →
      n ≤ p x → n ≤ p y → (R x y ↔ S x y) := by
  rw [show 51*B = 17*(3*B) by ring] at ht
  have hb' : BoundedCut p n (3*B) := by
    intro x hx
    have := hb x hx
    unfold InBox at *
    omega
  obtain ⟨S,hs,hh⟩ := ht.interpolate (by omega) hb'
  refine ⟨S,hs,?_⟩
  intro x y hx hy hx' hy'
  unfold InBox at hx hy
  constructor
  · exact hh _ _ (by unfold InBox; omega) (by unfold InBox; omega)
      (by unfold InBox; omega) (by unfold InBox; omega) hx' hy'
  · intro hr
    have hn : x ≠ y := by
      rintro rfl
      exact hs.asymm hr hr
    exact (ht.total hn).resolve_right (fun hyx => hs.asymm hr (hh _ _
      (by unfold InBox; omega) (by unfold InBox; omega) (by unfold InBox; omega)
      (by unfold InBox; omega) hy' hx' hyx))

/-- A direct bounded-window equivalent of the infinite clean completion
problem. Only the order inside [-7B,119B] matters on the right. -/
theorem local_triple_completion_iff (hp : Function.Injective p)
    (hB : 0 < B) (hb : BoundedCut p n B) :
    TripleCompletion p n ↔ Closed p n ∧ ∃ R, CleanOn p n R (-(7*B)) (119*B) ∧
      ∀ x y, Demand p n x y → R y x := by
  constructor
  · rintro ⟨S,hs,ht⟩
    exact ⟨hs.closed hp,S,⟨ht.toLine,fun a b _ _ _ => ht.free a b⟩,
      fun _ _ hd => hs.demands hd⟩
  · rintro ⟨hc,R,ht,hr⟩
    rw [show 119*B = 17*(7*B) by ring] at ht
    have hb' : BoundedCut p n (7*B) := by
      intro x hx
      have := hb x hx
      unfold InBox at *
      omega
    obtain ⟨S,hs,hh⟩ := ht.interpolate (by omega) hb'
    apply finish_of_demands hp hc hs
    intro x y hd
    have h₁ := hb _ (hd.1.trans hd.2.1)
    have h₂ := hb _ hd.2.1
    unfold InBox at h₁ h₂
    exact hh _ _ (by unfold InBox; omega) (by unfold InBox; omega)
      (by unfold InBox; omega) (by unfold InBox; omega)
      hd.2.2.2 hd.2.2.1 (hr _ _ hd)

end Erdos195
