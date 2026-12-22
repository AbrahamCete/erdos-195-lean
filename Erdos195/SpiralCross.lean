import Erdos195.SpiralDescent
import Erdos195.RippleCross

/-!
# An almost linear two-cut obstruction at every odd diameter

The box includes all witnesses of both directed demands. There is
no relation between the two clock scales and no arithmetic hypothesis
on the half-width.
-/

namespace Erdos195.Spiral
open Ripple RayMerge

variable {A B : Ray} {a b m J : ℕ}

theorem obstruction (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : Internal A (a+m)) (cb : Internal B (b+m))
    (e : a+b = 2*m) (large : 0 < m) (nk : ¬ Knot A B (a+m) (b+m))
    (J : ℕ) :
    (2*m+1)^J ≤ (cost J * ((flaws A a m).card+(flaws B b m).card))^(J+1) := by
  obtain ⟨p,hp,ht,h⟩ := local_order ha hb ca cb nk
  have E : 2*m+1 = a+b+1 := by omega
  have w := charges E rfl h ht
  exact (turns (panel_inj hp b) (panel_safe E h) ⟨m,rfl⟩ (by omega) J).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ w) _)

theorem crossing (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : Internal A (a+m)) (cb : Internal B (b+m))
    (e : a+b = 2*m) (large : 0 < m)
    (few : (cost J * ((flaws A a m).card+(flaws B b m).card))^(J+1) < (2*m+1)^J) :
    Knot A B (a+m) (b+m) := by
  by_contra nk
  exact few.not_ge (obstruction ha hb ca cb e large nk J)

/-- A literal crossing, without any restriction on prime factors. -/
theorem rectangle (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : Clean A) (cb : Clean B) (e : a+b = 2*m) (large : 0 < m)
    (few : (cost J * ((flaws A a m).card+(flaws B b m).card))^(J+1) < (2*m+1)^J) :
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x :=
  (crossing ha hb (internal ca _) (internal cb _) e large few).literal

theorem paired (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : Clean A) (cb : Clean B) (nc : NoCross A B) (e : a+b = 2*m) (large : 0 < m)
    (J : ℕ) :
    (2*m+1)^J ≤ (cost J * ((flaws A a m).card+(flaws B b m).card))^(J+1) := by
  by_contra! h
  obtain ⟨x,u,y,v,i,j,f,g⟩ := rectangle ha hb ca cb e large h
  exact nc x u y v i j f g

end Erdos195.Spiral
