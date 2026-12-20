import Erdos195.Cells

/-!
# An obstruction insensitive to the ordering of each low residue

Keep the stages, and within each stage keep only comparisons whose
split is below the cutoff. The order of each individual low word may be
changed arbitrarily. Nevertheless every grid pair forces an ordered four.
-/

namespace Erdos195.Thin

open Island Ray

variable {p : Plan} {f : ℕ ≃ ℤ} {i k : ℕ} {a b x y : ℤ}

structure Remix (p : Plan) (f : ℕ ≃ ℤ) : Prop where
  stages : ∀ {x y}, p.stage x < p.stage y → f.symm x < f.symm y
  low : ∀ {i k x y}, p.visit i x = i → p.visit i y = i → Split k x y → k < p.K i →
    code (p.e i) x < code (p.e i) y → f.symm (orient i x) < f.symm (orient i y)

theorem Plan.Realizes.remix (hf : p.Realizes f) : Remix p f := by
  constructor
  · intro x y h
    apply (hf _ _).mpr
    exact Prod.Lex.lt_iff.mpr (.inl h)
  · intro i k x y hx hy s hk he
    rcases lt_trichotomy (f.symm (orient i x)) (f.symm (orient i y)) with h | h | h
    · exact h
    · exact False.elim (s.ne (by simpa using congrArg (orient i) (f.symm.injective h)))
    · exact False.elim (lt_asymm he (p.local_low ((hf _ _).mp h) hy hx s.symm hk))

theorem Remix.neg (hr : Remix p f) (hx : p.visit i x = i+1) (hy : p.visit i y = i+1)
    (s : Split k x y) (hk : k < p.K (i+1)) (h : code (p.e i) y < code (p.e i) x) :
    f.symm (orient i x) < f.symm (orient i y) := by
  have he (z : ℤ) : orient (i+1) (rev z) = orient i z := by
    rw [orient_succ]
    unfold orient
    split <;> simp
  rw [← he,← he y]
  refine hr.low ?_ ?_ s.mirror hk ((s.mirror.congr (p.dual_low hk)).mpr (s.symm.dual_lt h))
  · unfold Plan.visit
    rw [he]
    exact hx
  · unfold Plan.visit
    rw [he]
    exact hy

theorem Remix.pos (hr : Remix p f) (hx : p.visit i x = i+2) (hy : p.visit i y = i+2)
    (s : Split k x y) (hk : k < p.K (i+1)) (h : code (p.e i) x < code (p.e i) y) :
    f.symm (orient i x) < f.symm (orient i y) := by
  have ht : k < p.K (i+2) := hk.trans (p.inc (by omega))
  rw [← orient_two i x,← orient_two i y]
  exact hr.low (by simpa [Plan.visit] using hx) (by simpa [Plan.visit] using hy) s ht
    ((s.congr (p.same_low hk)).mpr h)

namespace Pair

variable (w : Pair p i a b)
include w

theorem now : p.visit i a = i ∧ p.visit i b = i := by
  have := p.large i a
  have := w.first
  have := w.second
  have hv : p.V i b = p.V i a := congrArg scale w.tie.symm
  have h (x : ℤ) (hx : p.K i < x) (hu : x ≤ 19*(p.V i x:ℤ)) : p.visit i x = i :=
    p.present (le_of_not_gt (fun h => by have := p.old h; omega)) ⟨by omega,hu⟩
  exact ⟨h a (by omega) (by omega),h b (by omega) (by omega)⟩

omit w in
theorem ready (h : p.K i < x.natAbs) : i ≤ p.visit i x :=
  le_of_not_gt fun hh => h.not_ge (p.old hh)

/-- The points in the grid are actually visited in the high-to-low
    direction in the four-tier construction. -/
theorem order : p.Before i a b := by
  apply (p.cell_order w.now.1 w.now.2 w.tie (s := 1) (.inr ⟨rfl,w.spin⟩)).mpr
  have := p.large i a
  have := w.first
  have := w.second
  left
  unfold tier
  split_ifs <;> omega

theorem down (hr : Remix p f) (h : f.symm (orient i a) < f.symm (orient i b)) :
    Four f (orient i a) (orient i b) := by
  obtain ⟨k,s⟩ := split_exists (p.before_ne w.order)
  have := p.large i a
  have := p.bound i a
  have := w.first
  have := w.second
  have hc : p.Near i (2*b-a) := by unfold Plan.Near; omega
  have hd : p.Near i (3*b-2*a) := by unfold Plan.Near; omega
  have h₁ := p.negative (ready (by omega)) hc (by omega)
  have h₂ := p.negative (ready (by omega)) hd (by omega)
  have he : code (p.e i) (3*b-2*a) < code (p.e i) (2*b-a) :=
    (code_cases s.last.symm.ne _).resolve_right (fun hs =>
      lt_asymm w.spin ((s.order_last _).mp hs))
  unfold Four
  rw [← orient_third,← orient_last]
  exact ⟨h,hr.stages (show p.visit i b < p.visit i (2*b-a) by rw [w.now.2,h₁]; omega),
    hr.neg h₁ h₂ s.last (p.shallow s.last hc hd) he⟩

theorem up (hr : Remix p f) (h : f.symm (orient i b) < f.symm (orient i a)) :
    Four f (orient i b) (orient i a) := by
  obtain ⟨k,s⟩ := split_exists (p.before_ne w.order)
  have := p.large i a
  have := p.bound i a
  have := w.first
  have := w.second
  have hc : p.Near i (2*a-b) := by unfold Plan.Near; omega
  have hd : p.Near i (3*a-2*b) := by unfold Plan.Near; omega
  have hv : p.H i a = p.H i (2*a-b) := p.copies s w.tie s.symm.third.symm
  have hv' : p.H i (2*a-b) = p.H i (3*a-2*b) :=
    p.copies s.symm.third hv.symm s.symm.last
  have h₁ := p.positive (ready (by omega)) hc (by
    rw [show p.V i (2*a-b) = p.V i a from congrArg scale hv.symm]
    omega)
  have h₂ := p.positive (ready (by omega)) hd (by
    rw [show p.V i (3*a-2*b) = p.V i a from congrArg scale (hv.trans hv').symm]
    omega)
  unfold Four
  rw [← orient_third,← orient_last]
  exact ⟨h,hr.stages (show p.visit i a < p.visit i (2*a-b) by rw [w.now.1,h₁]; omega),
    hr.pos h₁ h₂ s.symm.last (p.shallow s.symm.last hc hd) ((s.symm.order_last _).mpr w.spin)⟩

theorem forced (hr : Remix p f) :
    Four f (orient i a) (orient i b) ∨ Four f (orient i b) (orient i a) := by
  have hn : f.symm (orient i a) ≠ f.symm (orient i b) :=
    fun he => p.before_ne w.order (by simpa using congrArg (orient i) (f.symm.injective he))
  rcases lt_or_gt_of_ne hn with h | h
  · exact .inl (w.down hr h)
  · exact .inr (w.up hr h)

end Pair

/-- Independence from all tie-breaking decisions inside low words. -/
theorem remix_grids (hr : Remix p f) (hs : p.Ordinary) (i : ℕ) :
    ∃ A B P : ℤ, 0 < P ∧ ∀ u v : ℕ, u ≤ i → v ≤ i →
      let a := orient i (A+u*P)
      let b := orient i (B+v*P)
      p.stage a = i ∧ p.stage b = i ∧ (Four f a b ∨ Four f b a) := by
  obtain ⟨A,B,P,hP,h⟩ := p.grid i hs
  exact ⟨A,B,P,hP,fun u v hu hv => ⟨(h u v hu hv).now.1,(h u v hu hv).now.2,
    (h u v hu hv).forced hr⟩⟩

end Erdos195.Thin
