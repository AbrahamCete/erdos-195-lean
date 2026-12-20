import Erdos195.ThinKey

/-! # Comparisons after the current stage -/

namespace Erdos195.Thin.Plan

open Island Ray

variable (p : Plan) {i k s : ℕ} {a b x y : ℤ}

theorem negative_order (h : p.Before i x y) (hf : i ≤ p.visit i x)
    (hx : p.Near i x) (hy : p.Near i y) (hn : x < 0) (hn' : y < 0) :
    code (p.e i) y < code (p.e i) x := by
  obtain ⟨k,t⟩ := split_exists (p.before_ne h)
  have hk := p.shallow t hx hy
  have hr (z : ℤ) : orient (i+1) (rev z) = orient i z := by
    rw [orient_succ]
    unfold orient
    split <;> simp
  have h₁ : p.visit (i+1) (rev x) = i+1 := by
    unfold visit
    rw [hr]
    exact p.negative hf hx hn
  have h₂ : p.visit (i+1) (rev y) = i+1 := by
    unfold visit
    rw [hr]
    exact p.negative (hf.trans (p.visits h)) hy hn'
  have hb : p.Before (i+1) (rev x) (rev y) := by
    unfold Before
    rwa [hr,hr]
  have hl := p.local_low hb h₁ h₂ t.mirror hk
  have hh := (t.mirror.congr (p.dual_low hk)).mp hl
  exact (code_cases t.symm.ne (p.e i)).resolve_right fun hg => lt_asymm hh (t.dual_lt hg)

theorem positive_order (h : p.Before i x y) (hf : i < p.visit i x)
    (hx : p.Near i x) (hy : p.Near i y) (hn : 0 ≤ x) (hn' : 0 ≤ y) :
    code (p.e i) x < code (p.e i) y := by
  obtain ⟨k,t⟩ := split_exists (p.before_ne h)
  have hk := p.shallow t hx hy
  have hf' := hf.trans_le (p.visits h)
  have h₁ : p.visit (i+2) x = i+2 := by
    unfold visit
    rw [orient_two]
    exact p.positive hf.le hx (p.outside hf hn)
  have h₂ : p.visit (i+2) y = i+2 := by
    unfold visit
    rw [orient_two]
    exact p.positive hf'.le hy (p.outside hf' hn')
  have hb : p.Before (i+2) x y := by simpa only [Before,orient_two] using h
  have hl := p.local_low hb h₁ h₂ t (hk.trans (p.inc (by omega)))
  exact (t.congr (p.same_low hk)).mp hl

theorem edge_here (h : p.Before i x y) (hx : p.visit i x = i)
    (he : p.H i x = p.H i y) (hs : Spin (p.e i) s x y) :
    Edge (p.V i x) s x y := by
  have hy : i ≤ p.visit i y := hx.ge.trans (p.visits h)
  rcases hy.eq_or_lt with hh | ht
  · exact (p.cell_order hx hh.symm he hs).mp h
  have hu := tier_here (p.here hx).1 (p.here hx).2
  left
  rcases lt_or_ge y 0 with hn | hn
  · rw [tier_neg hn]
    omega
  · have hb := p.outside ht hn
    rw [show p.V i y = p.V i x from congrArg scale he.symm] at hb
    rw [tier_pos hb]
    omega

/-- If the third point is not current, the last two are together on
    one of the tails. They therefore see one ordinary bit comparison. -/
theorem edge_last (h : p.Before i (2*b-a) (3*b-2*a)) (hf : i ≤ p.visit i (2*b-a))
    (hx : p.Near i (2*b-a)) (hy : p.Near i (3*b-2*a))
    (hb : p.Active i b) (he₁ : p.H i b = p.H i (2*b-a))
    (he₂ : p.H i (2*b-a) = p.H i (3*b-2*a))
    (hs : Spin (p.e i) s (2*b-a) (3*b-2*a)) :
    Edge (p.V i (2*b-a)) s (2*b-a) (3*b-2*a) := by
  rcases hf.eq_or_lt with hh | ht
  · exact p.edge_here h hh.symm he₂ hs
  right
  rcases lt_or_ge (2*b-a) 0 with hn | hn
  · have hn' : 3*b-2*a < 0 := by unfold Active at hb; omega
    have hc := p.negative_order h ht.le hx hy hn hn'
    have h₁ : s = 1 := (hs.resolve_left fun z => lt_asymm z.2 hc).1
    rw [tier_neg hn,tier_neg hn',h₁]
    decide
  · have hu := p.outside ht hn
    have hb' := hb.2
    rw [show p.V i b = p.V i (2*b-a) from congrArg scale he₁] at hb'
    have hl : 19*(p.V i (2*b-a):ℤ) < 3*b-2*a := by omega
    have hc := p.positive_order h ht hx hy hn (by omega)
    have h₀ : s = 0 := (hs.resolve_right fun z => lt_asymm z.2 hc).1
    rw [tier_pos hu,tier_pos hl,h₀]
    decide

theorem nearer (h : p.Before i x y) (hf : p.visit i x = i)
    (hu : 0 ≤ y) (hb : y ≤ 2*x + p.K i) : p.H i y ≤ p.H i x := by
  by_contra! hlt
  have hr : 65536 * p.V i x ≤ p.V i y := scale_ratio hlt
  have hl := (p.here hf).2
  have hg := p.large i x
  have hv : p.Active i y := ⟨hu,by omega⟩
  have hy : p.visit i y = i := p.present (hf.ge.trans (p.visits h)) hv
  exact hlt.not_ge (p.descends h hf hy)

end Erdos195.Thin.Plan
