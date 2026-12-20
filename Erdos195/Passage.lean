import Erdos195.Future

/-!
# Every ordered four comes from a single terminal cell

Anchor at the stage of the second point. If the first two have different
heights, the bit comparisons force a reversal, either at the current stage
or on one of the tails. A tie cannot involve an old point.
-/

namespace Erdos195.Thin

open Island Ray

structure Passage (p : Plan) (i : ℕ) (a b : ℤ) : Prop where
  now : p.visit i b = i
  ab : p.Before i a b
  bc : p.Before i b (2*b-a)
  cd : p.Before i (2*b-a) (3*b-2*a)

namespace Passage

variable {p : Plan} {i k s : ℕ} {a b : ℤ} (w : Passage p i a b)
include w

theorem early : p.visit i a ≤ i := (p.visits w.ab).trans w.now.le
theorem fresh : i ≤ p.visit i (2*b-a) := w.now.ge.trans (p.visits w.bc)
theorem later : i ≤ p.visit i (3*b-2*a) := w.fresh.trans (p.visits w.cd)
theorem active : p.Active i b := p.here w.now

theorem near : p.Near i (2*b-a) ∧ p.Near i (3*b-2*a) ∧ p.Near i (4*b-3*a) := by
  have := p.before_bound w.early
  have := p.before_bound w.now.le
  unfold Plan.Near
  omega

theorem minimum : -(p.K i:ℤ) ≤ a := by
  rcases w.early.eq_or_lt with he | ht
  · have := (p.here he).1
    omega
  · have := p.old ht
    omega

theorem old_positive (ho : p.visit i a < i) : 0 ≤ 2*b-a ∧ 0 ≤ 3*b-2*a := by
  have hb := w.active.1
  have hc : 0 ≤ 2*b-a := by
    by_contra! h
    exact w.fresh.not_gt (p.prior ho h (by omega))
  refine ⟨hc,?_⟩
  by_contra! h
  exact w.later.not_gt (p.prior ho h (by omega))

theorem tie : p.H i a = p.H i b := by
  have hn := p.before_ne w.ab
  obtain ⟨k,t⟩ := split_exists hn
  have copy (h : p.H i b = p.H i (2*b-a)) : p.H i a = p.H i b :=
    (p.copies t.third.symm h t.symm).symm
  have hx := w.near.1
  have hy := w.near.2.1
  rcases code_cases hn (p.e i) with h | h
  · have hc := (t.order_third _).mpr h
    rcases le_or_gt 0 (2*b-a) with hu | hu
    · have hl := w.minimum
      have hh := p.nearer w.bc w.now hu (by omega)
      exact copy (le_antisymm (p.rev_height hc) hh)
    · have := w.active.1
      have hd := p.negative_order w.cd w.fresh hx hy hu (by omega)
      exact False.elim (lt_asymm hd ((t.order_last _).mpr h))
  · rcases w.early.eq_or_lt with he | ht
    · exact le_antisymm (p.rev_height h) (p.descends w.ab he w.now)
    obtain ⟨hc,hd⟩ := w.old_positive ht
    have hg : code (p.e i) (3*b-2*a) < code (p.e i) (2*b-a) :=
      (code_cases t.last.symm.ne _).resolve_right (fun hs =>
        lt_asymm h ((t.order_last _).mp hs))
    rcases w.fresh.eq_or_lt with hh | hh
    · have := w.active.1
      have hl := p.nearer w.cd hh.symm hd (by omega)
      have hcd : p.H i (2*b-a) = p.H i (3*b-2*a) := le_antisymm (p.rev_height hg) hl
      exact copy (p.copies t.last hcd t.third).symm
    · exact False.elim (lt_asymm hg (p.positive_order w.cd hh hx hy hc hd))

theorem together : p.visit i a = i := by
  rcases w.early.eq_or_lt with he | ht
  · exact he
  have hb : b.natAbs ≤ 19 * p.V i b := by
    have := w.active
    unfold Plan.Active at *
    omega
  exact False.elim (p.isolated (p.old ht) hb (p.before_ne w.ab) w.tie)

theorem tied :
    p.H i a = p.H i b ∧ p.H i a = p.H i (2*b-a) ∧ p.H i a = p.H i (3*b-2*a) := by
  obtain ⟨k,t⟩ := split_exists (p.before_ne w.ab)
  have hc : p.H i b = p.H i (2*b-a) := p.copies t.symm w.tie.symm t.third.symm
  have hd : p.H i (2*b-a) = p.H i (3*b-2*a) := p.copies t.third hc.symm t.last
  exact ⟨w.tie,w.tie.trans hc,w.tie.trans (hc.trans hd)⟩

theorem escape (hs : Spin (p.e i) s a b) : Escape (p.V i a) s a b := by
  obtain ⟨k,t⟩ := split_exists (p.before_ne w.ab)
  obtain ⟨hab,hac,had⟩ := w.tied
  have hbc := hab.symm.trans hac
  have hcd := hac.symm.trans had
  have h₁ := p.edge_here w.ab w.together hab hs
  have h₂ := p.edge_here w.bc w.now hbc (hs.middle t)
  have h₃ := p.edge_last w.cd w.fresh w.near.1 w.near.2.1 w.active hbc hcd (hs.last t)
  have ha := p.here w.together
  have hb := w.active
  unfold Plan.Active at hb
  rw [show p.V i b = p.V i a from congrArg scale hab.symm] at hb h₂
  rw [show p.V i (2*b-a) = p.V i a from congrArg scale hac.symm] at h₃
  exact Thin.escape hs.le ha.1 ha.2 hb.1 hb.2 h₁ h₂ h₃

theorem no_fifth (h : p.Before i (3*b-2*a) (4*b-3*a)) : False := by
  obtain ⟨k,t⟩ := split_exists (p.before_ne w.ab)
  obtain ⟨s,hs⟩ := spin_exists (p.e i) t.ne
  obtain ⟨ha,_,hd⟩ := w.escape hs
  have hf := (hs.last t).middle t.last
  rw [show 2*(3*b-2*a)-(2*b-a) = 4*b-3*a by omega] at hf
  have hv := (p.here w.together).2
  rcases hd with ⟨hd,rfl⟩ | ⟨hd,rfl⟩
  · have hc := p.negative_order h w.later w.near.2.1 w.near.2.2 (by omega) (by omega)
    exact lt_asymm hc (hf.resolve_right fun he => by omega).2
  · have he : i < p.visit i (3*b-2*a) := by
      rcases w.later.eq_or_lt with he | ht
      · have := (p.here he.symm).2
        rw [show p.V i (3*b-2*a) = p.V i a from congrArg scale w.tied.2.2.symm] at this
        omega
      exact ht
    have hc := p.positive_order h he w.near.2.1 w.near.2.2 (by omega) (by omega)
    exact lt_asymm hc (hf.resolve_left fun he => by omega).2

end Passage

end Erdos195.Thin
