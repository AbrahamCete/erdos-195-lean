import Erdos195.CoveJoint

/-! # Pull back the same central interval to any arithmetic lane -/

namespace Erdos195.Cove
open Erdos195.Gale Finset

variable {p : Ranking} {T U : ℕ} {l r a b x y u v s d : ℤ}

private theorem stretch (c : Core l r a b) (hd : 0 < d) {i j : ℤ}
    (hi : Inside a b (s+i*d)) (hj : Inside a b (s+j*d)) (h : i ≤ j) :
    Inside l r (s+(i-320*(j-i))*d) ∧ Inside l r (s+(j+320*(j-i))*d) := by
  obtain ⟨_,_,_⟩ := c
  have := mul_le_mul_of_nonneg_right h hd.le
  unfold Inside at hi hj ⊢
  rw [sub_mul,add_mul,mul_assoc,sub_mul]
  constructor <;> constructor <;> linarith

theorem lane (w : Field p T l r) (g : Field p U l r)
    (c : Core l r a b) (hd : 0 < d)
    (hx : Inside a b (s+x*d)) (hy : Inside a b (s+y*d))
    (hu : Inside a b (s+u*d)) (hv : Inside a b (s+v*d))
    (ox : x%2 ≠ y%2) (ou : u%2 ≠ v%2)
    (ex : p (s+x*d) < T) (ey : T ≤ p (s+y*d))
    (eu : p (s+u*d) < U) (ev : U ≤ p (s+v*d)) : x%2=u%2 := by
  let i := min (min x y) (min u v)
  let j := max (max x y) (max u v)
  have site (z : ℤ) (e : z=x ∨ z=y ∨ z=u ∨ z=v) : Inside a b (s+z*d) := by
    rcases e with rfl|rfl|rfl|rfl <;> assumption
  have hi := site i (by unfold i;omega)
  have hj := site j (by unfold j;omega)
  have h : i ≤ j := by unfold i j;omega
  obtain ⟨hl,hr⟩ := stretch c hd hi hj h
  have f := w.line hd.ne' hl hr
  have f' := g.line hd.ne' hl hr
  have co : Core (i-320*(j-i)) (j+320*(j-i)) i j := ⟨h,by omega,le_rfl⟩
  have xi : Inside i j x := by unfold Inside i j;omega
  have yi : Inside i j y := by unfold Inside i j;omega
  have ui : Inside i j u := by unfold Inside i j;omega
  have vi : Inside i j v := by unfold Inside i j;omega
  rcases le_total T U with h|h
  · exact joint f f' co h xi yi ui vi ox ou ex ey eu ev
  exact (joint f' f co h ui vi xi yi ou ox eu ev ex ey).symm

end Erdos195.Cove
