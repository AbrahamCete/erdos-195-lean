import Erdos195.WindowPhase

/-!
# An adjacent colour change creates two incompatible jumps

Along a line of step two, a comparison and a later comparison
translate into each other by four until the first jump. Two
separate violations of this rule on that line are impossible.
-/

namespace Erdos195.Direction.Tier
open Directional

variable {R : RelationZ} {L H a b B : ℤ}

private theorem propagate (w : Tier R L H) (hl : L ≤ a) (hu : b+2 ≤ H) (hab : a ≤ b)
    (he : a%4 = b%4) (hj : ∀ z : ℤ, a ≤ z → z < b → z%2 = a%2 → ¬Jump R z 2) :
    R a (a+2) ↔ R b (b+2) := by
  have turn (x : ℤ) (hx : a ≤ x) (hx' : x ≤ b-2) (hp : x%2 = a%2) :
      R x (x+2) ↔ ¬ R (x+2) (x+4) := by
    refine ⟨fun h₀ h₁ => hj _ hx (by omega) hp ⟨h₀,h₁⟩,?_⟩
    exact fun hn => (w.either (a := x) (by omega) (by decide : (0:ℤ) < 2) (by decide)
      (by omega)).resolve_right hn
  obtain ⟨n,hn⟩ : ∃ n : ℕ, b = a+4*n := ⟨((b-a)/4).toNat,by omega⟩
  suffices ∀ k : ℕ, k ≤ n → (R a (a+2) ↔ R (a+4*k) (a+4*k+2)) by
    simpa only [← hn] using this n le_rfl
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have ht := turn (a+4*k+2) (by omega) (by omega) (by omega)
    rw [show a+4*k+2+2 = a+4*k+4 by omega,show a+4*k+2+4 = a+4*k+4+2 by omega] at ht
    rw [ih (by omega),turn (a+4*k) (by omega) (by omega) (by omega),ht,not_not,
      show a+4*((k+1:ℕ):ℤ) = a+4*k+4 by omega]

/-- At each of two adjoining intervals the signs differ from the
alternating prediction. The two jump starts must be distinct. -/
theorem zig (w : Tier R L H) (hL : L ≤ -B) (hH : B+2 ≤ H) (ha : Alone R B)
    (hB : 2 ≤ B) {x y z : ℤ} (hx : -B ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ B)
    (h₁ : x%4 = y%4) (h₂ : y%4 = z%4)
    (hl : ¬ (R x (x+2) ↔ R y (y+2))) (hr : ¬ (R y (y+2) ↔ R z (z+2))) : False := by
  have changes {u v : ℤ} (hu : -B ≤ u) (hv : v ≤ B)
      (huv : u ≤ v) (he : u%4 = v%4) (hn : ¬ (R u (u+2) ↔ R v (v+2))) :
      ∃ s : ℤ, u ≤ s ∧ s < v ∧ s%2 = u%2 ∧ Jump R s 2 := by
    by_contra ht
    exact hn (w.propagate (by omega) (by omega) huv he
      (fun s hs hs' he hj => ht ⟨s,hs,hs',he,hj⟩))
  obtain ⟨u,hu,hu',hp,hj⟩ := changes hx (by omega) hxy h₁ hl
  obtain ⟨v,hv,hv',hp',hk⟩ := changes (by omega) hz hyz h₂ hr
  have := ha u v 2 (by omega) (by omega) (by omega) (by omega) (by decide) hB (by decide)
    (by omega) hj hk
  omega

end Erdos195.Direction.Tier
