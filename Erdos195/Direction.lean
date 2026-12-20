import Erdos195.Chord

/-!
# Directional orders

Use x, x+h, … in spatial order, h > 0. A directional order forbids
a decreasing triple and an increasing four. We first prove the end
dilation rule: on a sufficiently padded lattice interval, a rise from
0 to 1 entails a rise from 0 to 3. No well-order is assumed.
-/

namespace Erdos195

structure Directional (R : RelationZ) : Prop extends Line R where
  falling : ∀ x h : ℤ, 0 < h → R (x+2*h) (x+h) → R (x+h) x → False
  rising : ∀ x h : ℤ, 0 < h → R x (x+h) → R (x+h) (x+2*h) →
    R (x+2*h) (x+3*h) → False

namespace Direction

structure Band (R : RelationZ) (n : ℕ) : Prop extends Line R where
  falling : ∀ a b c : ℤ, -(n:ℤ) ≤ c → a ≤ (n:ℤ)+3 →
    b < a → c = 2*b-a → R a b → R b c → False
  rising : ∀ a b c d : ℤ, -(n:ℤ) ≤ a → d ≤ (n:ℤ)+3 →
    a < b → c = 2*b-a → d = 3*b-2*a → R a b → R b c → R c d → False

structure Frame where
  R : RelationZ
  band : Band R 56
  zero : R 0 1
  three : R 3 0

namespace Frame

variable (f : Frame)

def L (x y : ℤ) := ¬f.R y x

theorem rev {x y : ℤ} (h : f.L x y → False) : f.L y x :=
  f.band.asymm (not_not.mp h)

theorem first : f.L 1 0 → False := fun h => h f.zero

theorem last : f.L 0 3 → False := fun h => h f.three

theorem strict {x y : ℤ} (hn : x ≠ y) (h : f.L x y) : f.R x y :=
  (f.band.total hn).resolve_right h

theorem cycle (x y z : ℤ) (h : x ≠ y ∧ y ≠ z) :
    f.L x y → f.L y z → f.L z x → False :=
  fun hab hbc hca => hca (f.band.trans (f.strict h.1 hab) (f.strict h.2 hbc))

theorem falling (a b c : ℤ) (h : -56 ≤ c ∧ a ≤ 59 ∧ b < a ∧ c = 2*b-a) :
    f.L a b → f.L b c → False := by
  obtain ⟨hl,hu,hab,hc⟩ := h
  exact fun ha hb => f.band.falling a b c hl hu hab hc
    (f.strict (by omega) ha) (f.strict (by omega) hb)

theorem rising (a b c d : ℤ) (h : -56 ≤ a ∧ d ≤ 59 ∧ a < b ∧ c = 2*b-a ∧ d = 3*b-2*a) :
    f.L a b → f.L b c → f.L c d → False := by
  obtain ⟨hl,hu,hab,hc,hd⟩ := h
  exact fun ha hb hf => f.band.rising a b c d hl hu hab hc hd
    (f.strict (by omega) ha) (f.strict (by omega) hb) (f.strict (by omega) hf)

end Frame
end Direction
end Erdos195
