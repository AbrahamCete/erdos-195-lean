import Erdos195.BoomWindow

/-! # Arbitrary internal orders and radial prices above three -/

namespace Erdos195.Spar
open Erdos195.Keel Erdos195.Mast Erdos195.Boom

def Wide (K x y : ℕ) := 0 < x ∧ 3*x < y ∧ K*(y-3*x) < x

def Safe (K H : ℕ) (r : ℕ → ℕ → Prop) :=
  ∀ {x y : ℕ}, Wide K x y → y ≤ H → r x y

def Sorted (K H : ℕ) (r : ℕ → ℕ → Prop) :=
  ∀ {x y : ℕ}, 0 < x → K*x ≤ y → y ≤ H → r x y

/-- x is on this ray, y is the distance of the omitted predecessor
on the other ray. Coordinates are distances to a common origin. -/
def Threat (r : ℕ → ℕ → Prop) (x y : ℕ) :=
  r x (x+(x+y)) ∧ r (x+(x+y)) (x+2*(x+y))

def Quiet (K H : ℕ) (r : ℕ → ℕ → Prop) :=
  ∀ {x y : ℕ}, 0 < y → K*y ≤ x → x+2*(x+y) ≤ H → ¬ Threat r x y

/-- Shift the origin by one; the filler at index zero is never tested. -/
def axis (r : ℕ → ℕ → Prop) (x y : ℕ) := 0<y ∧ (x=0 ∨ r (x-1) (y-1))

def scale (r : ℕ → ℕ → Prop) (d x y : ℕ) := r (x*d) (y*d)

variable {r : ℕ → ℕ → Prop} {d x y : ℕ}

theorem axis_iff (hx : 0 < x) (hy : 0 < y) : axis r x y ↔ r (x-1) (y-1) := by
  simp [axis,hx.ne',hy]

theorem axis_order (h : Track r) : Track (axis r) := by
  constructor
  · rintro a b c ⟨p,e|g⟩ ⟨q,f|w⟩
    · omega
    · exact ⟨q,Or.inl e⟩
    · omega
    exact ⟨q,Or.inr (h.trans g w)⟩
  · rintro a b ⟨p,e|g⟩ ⟨q,f|w⟩ <;> try omega
    exact h.asymm g w
  intro a b ne
  by_cases e : a=0
  · exact Or.inl ⟨by omega,Or.inl e⟩
  by_cases f : b=0
  · exact Or.inr ⟨by omega,Or.inl f⟩
  rw [axis_iff (by omega) (by omega),axis_iff (by omega) (by omega)]
  exact h.total (by omega)

theorem scale_order (h : Track r) (hd : 0 < d) : Track (scale r d) := by
  exact ⟨fun x y => h.trans x y,fun x y => h.asymm x y,
    fun ne => h.total (fun e => ne (Nat.eq_of_mul_eq_mul_right hd e))⟩

end Erdos195.Spar
