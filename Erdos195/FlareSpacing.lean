import Erdos195.FlareRelay

/-! # Two unit rises force an inward triple at the square-root scale

Here a double rise means an increasing triple, not two disjoint triples.
An earlier double rise can replace three external markers in the
synchronization argument. The three reflected intervals are disjoint
and small enough to fit in a single patch.
-/

namespace Erdos195.Flare
open Tide

variable {p : Ranking} {x y O : ℤ} {n : ℕ}

theorem Run.before (w : Run p O n) (hy : Asc p y 1)
    (hx : O ≤ x) (hb : y-100 ≤ x) (hl : x ≤ y) (he : x%2 = y%2) : Rise p x := by
  by_cases h : x = y
  · exact h.symm ▸ hy.1
  have ht : (1:ℤ) ≤ 2^n := one_le_pow₀ (by decide)
  have hy' : Rise p (y+1) := by
    unfold Rise; rw [show y+1+1 = y+2*1 by ring]; exact hy.2
  exact (w.either hx).resolve_right fun hr =>
    w.band.zigzag (by omega : O ≤ x+1) (by omega : x+1 < y) (by omega : y < y+1)
      (by omega) (by omega) (by omega) hr hy.1 hy'

theorem Run.after (w : Run p O n) (ho : O ≤ y) (hy : Asc p y 1)
    (hl : y < x) (hb : x ≤ y+100) (he : x%2 ≠ y%2) : Rise p x := by
  have hy' : Rise p (y+1) := by
    unfold Rise; rw [show y+1+1=y+2*1 by ring]; exact hy.2
  by_cases h : x = y+1
  · exact h.symm ▸ hy'
  have ht : (1:ℤ) ≤ 2^n := one_le_pow₀ (by decide)
  have hr : Rise p (x-1) ∨ Rise p x := by
    simpa only [sub_add_cancel] using w.either (by omega : O ≤ x-1)
  exact hr.resolve_left fun hc =>
    w.band.zigzag ho (by omega : y < y+1) (by omega : y+1 < x-1)
      (by omega) (by omega) (by omega) hy.1 hy' hc

/-- A marker can either be an outgoing edge or be known to occur
before the entire small interval of candidate centres. -/
def Marker (p : Ranking) (O a y : ℤ) : Prop :=
  Guard p a ∧ ((O ≤ a ∧ Rise p a) ∨ ∀ t, y-56 ≤ t → t ≤ y+7 → p a < p t)

variable {reach : ℤ}

theorem Access.ripple (w : Access p O n reach) (hy : Asc p y 1) (ho : O ≤ y-56)
    (hx : x < y-56) (hd : y-x+108 ≤ reach) (hp : x%2 ≠ y%2)
    (h₁ : Marker p O x y) (h₂ : Marker p O (x+1) y)
    (h₃ : Marker p O (x-100) y) : False := by
  have ht : (1:ℤ) ≤ 2^n := one_le_pow₀ (by decide)
  obtain ⟨a,ha,ha',ha'',hA⟩ := w.echo (b := y-56) h₁.1 ho hx (by omega) (by omega)
    (h₁.2.imp_right fun h i hi hi' => h _ (by omega) (by omega))
    (fun _ hi hi' => w.before hy (by omega) (by omega) (by omega) (by omega))
  obtain ⟨b,hb,hb',hb'',hB⟩ := w.echo (b := y+1) h₂.1 (by omega) (by omega)
    (by omega) (by omega) (h₂.2.imp_right fun h i hi hi' => h _ (by omega) (by omega))
    (fun _ hi hi' => w.after (by omega) hy (by omega) (by omega) (by omega))
  obtain ⟨c,hc,hc',hc'',hC⟩ := w.echo (b := y-6) h₃.1 (by omega) (by omega)
    (by omega) (by omega) (h₃.2.imp_right fun h i hi hi' => h _ (by omega) (by omega))
    (fun _ hi hi' => w.before hy (by omega) (by omega) (by omega) (by omega))
  exact w.band.zigzag (by omega : O ≤ a) (by omega : a < b) (by omega : b < c)
    (by omega) (by omega) (by omega) hA hB hC

private theorem close (w : Run p O n) (ho : O ≤ x) (h : x < y)
    (hd : y-x ≤ 56) (hx : Asc p x 1) (hy : Asc p y 1) : False := by
  have ht : (1:ℤ) ≤ 2^n := one_le_pow₀ (by decide)
  have hr : Rise p (x+1) := by unfold Rise; rw [show x+1+1=x+2*1 by ring]; exact hx.2
  by_cases he : x%2 = y%2
  · exact w.band.zigzag ho (by omega : x < x+1) (by omega : x+1 < y)
      (by omega) (by omega) (by omega) hx.1 hr hy.1
  have hs : Rise p (y+1) := by unfold Rise; rw [show y+1+1=y+2*1 by ring]; exact hy.2
  exact w.band.zigzag ho (by omega : x < x+1) (by omega : x+1 < y+1)
    (by omega) (by omega) (by omega) hx.1 hr hs

/-- Before another double rise, a second one must start in the
opposite parity. We do not assume there are no intervening turns. -/
private theorem intervening {y : ℤ} (w : Run p O n) (ho : O ≤ x) (hx : Asc p x 1)
    (hl : x < y) (hy : Rise p y) (he : x%2 = y%2) :
    ∃ z, x < z ∧ z < y ∧ x%2 ≠ z%2 ∧ Asc p z 1 := by
  by_cases hr : Rise p (y-1)
  · exact ⟨y-1,by omega,by omega,by omega,hr,by
      rw [show y-1+1 = y by ring,show y-1+2*1=y+1 by ring]; exact hy⟩
  have hu : Rise p (y-2) := (w.either (by omega : O ≤ y-2)).resolve_right
    (by rwa [show y-2+1=y-1 by ring])
  have ht : Rise p (x+1) := by unfold Rise; rw [show x+1+1=x+2*1 by ring]; exact hx.2
  have hn : y-1 ≠ x+1 := by rintro h; exact hr (h.symm ▸ ht)
  obtain ⟨z,hz,hz',hp,ht'⟩ := intervening w ho hx (by omega : x < y-2) hu (by omega)
  exact ⟨z,hz,by omega,hp,ht'⟩
termination_by (y-x).toNat
decreasing_by omega

/-- In a tail equipped with local no-fall windows of radius O(2^n),
increasing unit triples are separated by the comparison distance. -/
theorem Access.spacing (w : Access p O n reach) (ho : O ≤ x-100)
    (hf : ∀ a ≥ x-100, Guard p a) (hl : x < y) (hx : Asc p x 1) (hy : Asc p y 1) :
    reach < y-x+108 := by
  by_contra! h
  have hr : Rise p (x+1) := by unfold Rise; rw [show x+1+1=x+2*1 by ring]; exact hx.2
  have ha := w.before hx ho (by omega) (by omega) (by omega)
  have next (z : ℤ) (hz : x < z) (hz' : z ≤ y) (hp : x%2 ≠ z%2) (ht : Asc p z 1) :
      False := by
    by_cases hc : z-x ≤ 56
    · exact close w.toRun (by omega) hz hc hx ht
    exact w.ripple (x := x) ht (by omega) (by omega) (by omega) hp
      ⟨hf _ (by omega),.inl ⟨by omega,hx.1⟩⟩ ⟨hf _ (by omega),.inl ⟨by omega,hr⟩⟩
      ⟨hf _ le_rfl,.inl ⟨ho,ha⟩⟩
  by_cases hp : x%2 = y%2
  · obtain ⟨z,hz,hz',he,ht⟩ := intervening w.toRun (by omega) hx hl hy.1 hp
    exact next z hz hz'.le he ht
  exact next y hl le_rfl hp hy

end Erdos195.Flare
