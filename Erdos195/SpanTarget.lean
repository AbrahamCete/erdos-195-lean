import Erdos195.SpanEdge

/-! # A late sibling remains late at the time of the first late point -/

namespace Erdos195.Span

def Band (a : ℤ) := 110 ≤ a ∧ a ≤ 179

namespace Rapid
open Finset

variable {w : Rapid} {a b d l x y i u v z : ℤ}

/-- The auxiliary last endpoint lies eight rows beyond the given row.
Its residue is prescribed, not chosen after comparing the endpoints. -/
theorem target (hu : Band u) (hv : Band v) (hy : w.Floor (-u) y)
    (ht : Tile b l d) (hs : Tile (b+l) l d) (hg : Visits v b l)
    (hr : w.In (b+l) l x) :
    ∃ z, (w.axis v+8)*w.m ≤ z ∧ z < (w.axis v+8)*w.m+w.m ∧ z%d = x%d ∧
      w.p y < w.p z := by
  let i := w.axis (-u)
  let k := w.axis v+8
  let A := cell w.m d x
  have hm := w.pos
  have hj := w.stride
  have hi : 0 ≤ i := by
    unfold Band at hu
    exact (w.sample (-u) i (by omega) (by omega) (by unfold i axis; omega)
      (by unfold i axis; omega)).1
  have hk : k ≤ w.n := (w.around hg (show w.Around v k by unfold Around k; omega)).2.1
  have hik : i < k := by
    have := mul_pos (show 0 < (u+v) by unfold Band at *; omega) (show 0 < w.j by omega)
    rw [add_mul] at this
    unfold i k axis; rw [neg_mul]; omega
  have hd := (w.mesh ht).dv
  have hh : ∀ r ∈ A, w.t ≤ w.p (k*w.m+r) := by
    intro r h
    obtain ⟨hl,he⟩ := mem_cell.mp h
    rw [mem_row] at hl
    have h' : w.In (b+l) l (k*w.m+r) := (hr.iff_mod hs).mpr (by rwa [offset hd])
    exact late_of_gap h' ht hs hg le_rfl (by unfold Zone k; rw [add_mul]; omega)
  let B := early w.p w.m k (w.p y)
  have he : w.cut k ⊆ B := by
    intro r h
    obtain ⟨h₁,h₂⟩ := mem_early.mp h
    exact mem_early.mpr ⟨h₁,lt_of_lt_of_le h₂ hy.2.1⟩
  have hf := w.flow i k (w.p y) hi hik.le hk
    (w.clear_axis (by unfold Band at hu;omega) (by unfold Band at hu;omega))
    (w.clear v k hg.low hg.high (by unfold k axis;omega) (by unfold k axis;omega))
  unfold i at hf
  rw [hy.threshold] at hf
  change 4*(wt B - wt (w.cut i) - (wt (w.cut k) - wt (w.cut i))) < w.s at hf
  have hn : ∃ r ∈ A, r ∉ B := by
    by_contra! h
    have hj : A ⊆ B \ w.cut k :=
      fun r g => mem_sdiff.mpr ⟨h r g,fun h' => not_lt.mpr (hh r g) (mem_early.mp h').2⟩
    have hc := wt_mono hj
    rw [wt_diff he] at hc
    have : w.s ≤ wt A := w.wide ht x
    have := w.large
    omega
  obtain ⟨r,hr,hr'⟩ := hn
  obtain ⟨hr₁,hr₂⟩ := mem_cell.mp hr
  have hh' : w.p y ≤ w.p (k*w.m+r) := (mem_new hr₁).mp hr'
  have := mem_row.mp hr₁
  refine ⟨k*w.m+r,by unfold k; omega,by unfold k; omega,by rwa [offset hd],?_⟩
  apply lt_of_le_of_ne hh'
  intro h
  have h₁ := w.board.inj h
  have h₂ : i*w.m ≤ y ∧ y < i*w.m + w.m := hy.1
  have h₃ := mul_le_mul_of_nonneg_right (show i+1 ≤ k by omega) hm.le
  rw [add_mul,one_mul] at h₃
  omega

end Rapid
end Erdos195.Span
