import Erdos195.WindowRow
import Erdos195.Sandwich

/-! # The finite parity sandwich with linear padding -/

namespace Erdos195.Direction

def SandwichOn (R : RelationZ) (M : ℤ) := ∃ (j : ℤ) (A : ℤ → Prop),
  0 ≤ j ∧ j < 2 ∧ (∀ x y, x ≤ y → A y → A x) ∧
  ∀ x y, -M ≤ x → x ≤ M → -M ≤ y → y ≤ M →
    x%2 = j → y%2 ≠ j → (R x y ↔ A x)

namespace Tier.Core

variable {R : RelationZ} {L H x y M j : ℤ}

private theorem odd (c : Core R L H M j) (hx : -M ≤ x) (hx' : x ≤ M)
    (hj : x%2 = j) (k : ℕ) (hu : 2*(k:ℤ)+1 ≤ 2*M) :
    R x (x+(2*(k:ℤ)+1)) ↔ R x (x+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x+(2*((k+1:ℕ):ℤ)+1) = x+(2*(k:ℤ)+1)+2 by omega,
      ← c.adjacent hx hx' hj (by omega) (by omega) (by omega)]
    exact ih (by omega)

theorem row (c : Core R L H M j) (hx : -M ≤ x) (hx' : x ≤ M)
    (hy : -M ≤ y) (hy' : y ≤ M) (hj : x%2 = j) (hk : y%2 ≠ j) :
    R x y ↔ R x (x+1) := by
  by_cases hb : x < y
  · have hh := c.odd hx hx' hj ((y-x)/2).toNat (by omega)
    rwa [show x+(2*(((y-x)/2).toNat:ℤ)+1) = y by omega] at hh
  · have hh := c.odd hx hx' hj ((x-y)/2).toNat (by omega)
    rw [show 2*(((x-y)/2).toNat:ℤ)+1 = x-y by omega,
      c.mirror hx hx' hj (by omega) (by omega) (by omega),
      show x-(x-y) = y by omega] at hh
    exact hh

private theorem earlier (c : Core R L H M j) (hx : -M ≤ x) (hj : x%2 = j)
    (n : ℕ) (hu : x+2*n ≤ M) (he : R (x+2*n) (x+2*n+1)) : R x (x+1) := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    have hl := c.lower
    have hr := c.upper
    have hm := c.large
    let y : ℤ := x+2*n
    have hy : -M ≤ y := by unfold y; omega
    have hy' : y+2 ≤ M := by unfold y; omega
    have hc : R (y+2) (y+1) := (c.row (x := y+2) (y := y+1) (by omega)
      hy' (by omega) (by omega) (by unfold y; omega) (by unfold y; omega)).mpr
      (by simpa only [Nat.cast_succ, mul_add, mul_one, ← add_assoc, y] using he)
    apply ih (by omega)
    exact (c.either (a := y) (by omega) (by decide : (0:ℤ) < 1) (by decide)
      (by omega)).resolve_right (c.asymm hc)

theorem sandwich (c : Core R L H M j) : SandwichOn R M := by
  let A (x : ℤ) := ∃ z, x ≤ z ∧ z ≤ M ∧ z%2 = j ∧ R z (z+1)
  refine ⟨j,A,c.bit.1,c.bit.2.1,?_,?_⟩
  · rintro x y he ⟨z,hz,hz',hp,hr⟩
    exact ⟨z,he.trans hz,hz',hp,hr⟩
  · intro x y hx hx' hy hy' hj hk
    rw [c.row hx hx' hy hy' hj hk]
    refine ⟨fun h => ⟨x,le_rfl,hx',hj,h⟩,?_⟩
    rintro ⟨z,hz,hz',hp,he⟩
    apply c.earlier hx hj ((z-x)/2).toNat (by omega)
    rwa [show x+2*(((z-x)/2).toNat:ℤ) = z by omega]

end Tier.Core

/-- Only relations in the indicated padded region matter. The padding
is a fixed multiple, independent of the order and the scale. -/
theorem tier_sandwich {R : RelationZ} {L H M : ℤ} (w : Tier R L H)
    (hm : 0 < M) (hl : L ≤ -14000*M) (hu : 14000*M ≤ H) : SandwichOn R M := by
  obtain ⟨j,hj⟩ := w.phase (D := 8*M) (by omega) (by omega) (by omega)
  exact (show Tier.Core R L H M j from ⟨w,hm,hl,hu,hj⟩).sandwich

theorem local_sandwich {R : RelationZ} {L H M : ℤ} (w : Window R L H)
    (hm : 0 < M) (hl : L ≤ -14000*M) (hu : 14000*M ≤ H) : SandwichOn R M :=
  tier_sandwich w.tier hm hl hu

end Erdos195.Direction
