import Erdos195.SailSpine
import Erdos195.SurfHalo
import Erdos195.TidePack

/-!
# Certifying a spine by a stopped set

Every turn marks its actual dyadic cell; no multiplicities are used.
An arbitrary integer ranking is allowed if the exact dyadic cells of
all four-term progressions in the indicated range are marked as well.
-/

namespace Erdos195.Sail
open Chord Tide Surf Beacon

/-- A monotone four written in increasing time, hence with signed step. -/
def Quad (p : Ranking) (x d : ℤ) := Asc p x d ∧ p (x+2*d) < p (x+3*d)

def Crash (w : Board) (i : ℕ) (x : ℤ) :=
  Band w.lo w.hi x ∧ ∃ z : ℤ, z%2 = 1 ∧ Band w.lo w.hi (x+3*(2^i*z)) ∧ Quad w.p x (2^i*z)

/-- `i` is the exact valuation of the step of a four-term progression.
For a turn it gives the entire step. -/
def Event (w : Board) (i : ℕ) (x : ℤ) :=
  (Band w.lo w.hi x ∧ Turn w.p (2^i) x) ∨ Crash w i x

def Veil (w : Board) (Z : Stop) (n : ℕ) :=
  ∀ i ≤ n, ∀ x, Event w i x → Z.mark i x

variable {w : Board} {Z : Stop} {n i : ℕ} {a s x r : ℤ}

theorem Crash.up (h : Crash (w.down r) i x) : Crash w (i+1) (2*x+r) := by
  obtain ⟨hb₀,z,hz,hb,hq⟩ := h
  refine ⟨(w.band ..).mp hb₀,z,hz,?_,?_⟩
  · rw [show 2*x+r+3*(2^(i+1)*z)=2*(x+3*(2^i*z))+r by ring]
    exact (w.band ..).mp hb
  simp only [Quad,Asc,Board.down,child] at hq ⊢
  rw [show 2*(x+2^i*z)+r=2*x+r+2^(i+1)*z by ring,
    show 2*(x+2*(2^i*z))+r=2*x+r+2*(2^(i+1)*z) by ring,
    show 2*(x+3*(2^i*z))+r=2*x+r+3*(2^(i+1)*z) by ring] at hq
  exact hq

theorem lift_turn (t : Turn (w.down r).p (2^i) x) :
    Turn w.p (2^(i+1)) (2*x+r) := by
  simp only [Turn,Fast,Board.down,child] at t ⊢
  rw [show 2*(x+2^i)+r=2*x+r+2^(i+1) by ring,
    show 2*(x+2^i+2^i)+r=2*x+r+2^(i+1)+2^(i+1) by ring] at t
  exact t

theorem Event.up (h : Event (w.down r) i x) : Event w (i+1) (2*x+r) :=
  h.imp (fun ⟨e,t⟩ => ⟨(w.band ..).mp e,lift_turn t⟩) Crash.up

theorem Veil.down (h : Veil w Z (n+1)) (r : ℤ) :
    Veil (w.down r) (Z.part 1 r) n := by
  intro i hi x he
  rw [Stop.part_mark,pow_one,Nat.add_comm]
  exact h _ (by omega) _ he.up

theorem light (hs : 2*Z.size < 1) (hi : i ≤ 1) : ¬ Z.mark i x := by
  intro he
  have hh : (Z.part 1 x).size = 1 := Stop.packed (Z.grow hi he)
  have := Z.split_two 0 x
  rw [Stop.part_move (r := 0) (k := 0) (s := x) (by simp), Stop.part_zero] at this
  linarith [(Z.part 1 (2^0+x)).size_nonneg]

theorem guard (h : ∀ i ≤ n, ∀ x, Crash w i x → Z.mark i x) (hs : 2*Z.size < 1) :
    Guard w.p w.lo w.hi 2 := by
  rintro b y x a _ z hb _ _ ha ⟨i,rfl⟩ ht hz ey eb ea h₁ h₂ h₃
  have hi : i = 0 := by
    have : i < 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^i < 2^1 by rw [pow_one];exact_mod_cast ht)
    omega
  apply light (x := b) hs (show i ≤ 1 by omega)
  apply h _ (by omega)
  refine ⟨hb,-z,by omega,?_,?_⟩
  · rwa [mul_neg,show b+3* -(2^i*z) = a by omega]
  rw [mul_neg]
  unfold Quad Asc
  rw [show b+ -(2^i*z)=y by omega,show b+2* -(2^i*z)=x by omega,
    show b+3* -(2^i*z)=a by omega]
  exact ⟨⟨h₁,h₂⟩,h₃⟩

theorem Veil.calm (h : Veil w Z (n+1)) (hs : 2*Z.size < 1) : Calm w := by
  have no (x : ℤ) (hx : Band w.lo w.hi x) (i : ℕ) (hi : i ≤ 1) : ¬ Turn w.p (2^i) x :=
    fun ht => light hs hi (h _ (by omega) _ (.inl ⟨hx,ht⟩))
  constructor
  · rintro x _ hx _ ⟨i,rfl⟩ ht
    have hi : i ≤ 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^i ≤ 2^1 by rw [pow_one];exact_mod_cast ht)
    have := no x hx i hi
    unfold Turn at this;tauto
  exact guard (n := n+1) (fun i hi x he => h i hi x (.inr he)) hs

theorem Veil.spine (h : Veil w Z (n+1)) (hs : 2*Z.size < 1) : Spine w n := by
  induction n generalizing w Z with
  | zero => exact h.calm hs
  | succ n ih =>
    refine ⟨h.calm hs,?_⟩
    by_cases h₀ : 2*(Z.part 1 0).size < 1
    · exact ⟨0,by decide,ih (h.down 0) h₀⟩
    have he := Z.split_two 0 0
    rw [Stop.part_zero,pow_zero,add_zero] at he
    exact ⟨1,by decide,ih (h.down 1) (by linarith)⟩

end Erdos195.Sail
