import Erdos195.CrestRays

/-! # A finite calculus for forced comparisons of rational dilates -/

namespace Erdos195.Keel

/-- No four in *one* temporal direction on the positive coordinates.
Only the strict order and the rising-four prohibition are used. -/
structure Chart (r : ℕ → ℕ → Prop) : Prop where
  trans : ∀ {i j k}, r i j → r j k → r i k
  asymm : ∀ {i j}, r i j → r j i → False
  total : ∀ {i j}, i ≠ j → r i j ∨ r j i
  safe : ∀ {a b c d}, a < b → a+c=2*b → b+d=2*c → r a b → r b c → r c d → False

/-- A slope strictly below two, approached from inside a prescribed open cone. -/
def Near (K a b : ℕ) := a < b ∧ b < 2*a ∧ K*(2*a-b) < a

def Uniform (K N : ℕ) (r : ℕ → ℕ → Prop) :=
  ∀ a b, Near K a b → b ≤ N → r a b

variable {K N M a b c d t : ℕ} {r : ℕ → ℕ → Prop}

theorem Chart.zoom (h : Chart r) (ht : 0 < t) : Chart (fun i j => r (i*t) (j*t)) := by
  refine ⟨fun x y => h.trans x y,fun x y => h.asymm x y,?_,?_⟩
  · intro i j ne
    exact h.total fun e => ne (Nat.eq_of_mul_eq_mul_right ht e)
  intro a b c d hab hc hd
  refine h.safe (Nat.mul_lt_mul_of_pos_right hab ht) ?_ ?_
  · rw [←add_mul,hc,mul_assoc]
  · rw [←add_mul,hd,mul_assoc]

theorem Near.zoom (h : Near K a b) (ht : 0 < t) : Near K (a*t) (b*t) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  refine ⟨Nat.mul_lt_mul_of_pos_right h₁ ht,?_,?_⟩
  · rw [←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h₂ ht
  rw [←mul_assoc,←Nat.sub_mul,←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right h₃ ht

theorem Uniform.zoom (h : Uniform K M r) (ht : 0 < t) (hn : N*t ≤ M) :
    Uniform K N (fun i j => r (i*t) (j*t)) := fun _ _ hab hb =>
  h _ _ (hab.zoom ht) ((Nat.mul_le_mul_right _ hb).trans hn)

/-- A finite uniform cone implies this comparison after clearing a fixed
denominator. All coordinates in a normalized witness can be made integral. -/
def Forces (K a b : ℕ) :=
  ∃ D : ℕ, 0 < D ∧ ∃ N : ℕ, ∀ {r}, Chart r → Uniform K N r → r (a*D) (b*D)

theorem Near.forces (h : Near K a b) : Forces K a b := by
  refine ⟨1,by decide,b,fun _ g => ?_⟩
  simpa only [mul_one] using g a b h le_rfl

theorem Forces.zoom (h : Forces K a b) (ht : 0 < t) : Forces K (a*t) (b*t) := by
  obtain ⟨D,hd,N,f⟩ := h
  refine ⟨D,hd,N*t,fun h g => ?_⟩
  rw [mul_right_comm a t,mul_right_comm b t]
  exact f (h.zoom ht) (g.zoom ht le_rfl)

theorem Forces.reduce (h : Forces K (a*t) (b*t)) (ht : 0 < t) : Forces K a b := by
  obtain ⟨D,hd,N,f⟩ := h
  refine ⟨t*D,by positivity,N,fun g u => ?_⟩
  rw [←mul_assoc,←mul_assoc]
  exact f g u

end Erdos195.Keel
