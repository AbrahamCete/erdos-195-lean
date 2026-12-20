import Erdos195.BridgeEdge

/-!
# A relay on exponentially spaced meshes

Pass a comparison at distance y to the same question at distance at
most y/4, using only two positions on the left and four on the right.
The last mesh can stop at the square of a fixed row length. Thus no
test is needed at an arbitrary large odd step in the original lattice.
-/

namespace Erdos195.Direction.Relay

variable {R : RelationZ} {a b x y q H M : ℤ}

def zoom (R : RelationZ) (a q : ℤ) : RelationZ :=
  fun i j => R (a+q*i) (a+q*j)

theorem twice (R : RelationZ) (a q b d : ℤ) :
    zoom (zoom R a q) b d = zoom R (a+q*b) (q*d) := by
  funext i j
  unfold zoom
  ring_nf

/-- Two consecutive starts supply an outgoing edge. Four consecutive
endpoints supply an incoming edge a double step away in either parity. -/
theorem ends (w : Corridor R 0 H) (hy : 5 ≤ y) :
    ∃ i j : ℤ, 0 ≤ i ∧ i ≤ 1 ∧ y-3 ≤ j ∧ j ≤ y ∧
      (j-i)%2 = 1 ∧ R i (i+1) ∧ R (j-2) j := by
  have hp := w.pos
  have hx : ∃ i : ℤ, 0 ≤ i ∧ i ≤ 1 ∧ R i (i+1) := by
    rcases (w.patch 0 le_rfl).either (a := 0) (by omega) (by decide : (0:ℤ) < 1)
      (by omega) with h|h
    · exact ⟨0,by omega,by omega,h⟩
    exact ⟨1,by omega,by omega,h⟩
  obtain ⟨i,hi,hu,hr⟩ := hx
  let z := y-(y-i-1)%2
  have h₀ : y-1 ≤ z ∧ z ≤ y ∧ (z-i)%2 = 1 := by unfold z; omega
  rcases (w.patch y (by omega)).either (a := z-4) (by omega) (by decide : (0:ℤ) < 2)
      (by omega) with h|h
  · exact ⟨i,z-2,hi,hu,by omega,by omega,by omega,hr,by
      rwa [show z-2-2 = z-4 by omega,show z-2 = z-4+2 by omega]⟩
  exact ⟨i,z,hi,hu,by omega,by omega,h₀.2.2,hr,by
    rwa [show z-4+2 = z-2 by omega,show z-4+2*2 = z by omega] at h⟩

/-- Only meshes 1,4,16,... are needed, up to 4y/M² (or 1). -/
structure Tower (R : RelationZ) (M y : ℤ) : Prop where
  base : Corridor R 0 (4*M)
  next : ∀ a : ℤ, 0 ≤ a → ∀ k : ℕ, 4^k*M*M ≤ 4*y →
    Corridor (zoom R a (4^k)) 0 (4*M)

theorem Tower.down (h : Tower R M y) (ha : 0 ≤ a) (hm : M*M ≤ y)
    (hb : 4*b ≤ y) : Tower (zoom R a 4) M b := by
  refine ⟨h.next a ha 1 (by simpa only [pow_one,mul_assoc] using
    mul_le_mul_of_nonneg_left hm (by decide : (0:ℤ) ≤ 4)),?_⟩
  intro z hz k hk
  rw [twice,← pow_succ']
  apply h.next _ (by omega)
  rw [pow_succ',mul_assoc,mul_assoc,← mul_assoc ((4:ℤ)^k)]
  omega

/-- The anchor at zero sees a right endpoint through a single incoming
edge in its child. No preference consistency is assumed between patches. -/
theorem baton {R : RelationZ} {y : ℤ} {n : ℕ} (em : M = 2^n) (hm : 1000 ≤ M) (h : Tower R M y)
    (hy : 0 < y) (hp : y%2 = 1) (hl : R 0 1) (hr : R (y-2) y) : R 0 y := by
  have w := h.base
  by_cases small : y ≤ M*M
  · exact w.arriving (n := n) le_rfl hy (by rw [← em]; omega)
      (by omega) (by decide : (0:ℤ) < 2) (by decide)
      (by rw [← em]; omega) (by simpa using hl) hr
  have hy' : M < y := lt_of_le_of_lt (le_mul_of_one_le_right (by omega : 0 ≤ M) (by omega : 1 ≤ M)) (by omega)
  let r := (y-3)%4+1
  let b := (y-2-r)/4
  have he : y-2 = r+4*b := by unfold b r; omega
  have hb : 5 ≤ b := by unfold b r; omega
  have hq : 1 ≤ r ∧ r ≤ 4 ∧ r%2 = 1 := by unfold r; omega
  have cell := h.next r (by omega) 1 (by rw [pow_one,mul_assoc]; omega)
  rw [pow_one] at cell
  obtain ⟨i,j,hi,hi',hj,hj',ho,hs,ht⟩ := ends cell hb
  let u := r+4*i
  have hu : 0 < u ∧ u ≤ 8 ∧ u%2 = 1 := by unfold u; omega
  have hz : r+4*j = u+4*(j-i) := by unfold u; ring
  have hs' : zoom R u 4 0 1 := by
    simpa [zoom,u,mul_add,add_assoc] using hs
  have ht' : zoom R u 4 (j-i-2) (j-i) := by
    unfold zoom u
    rw [show r+4*i+4*(j-i-2) = r+4*(j-2) by ring,
      show r+4*i+4*(j-i) = r+4*j by ring]
    exact ht
  have ha := w.right_one le_rfl hu.1 (by omega) (by omega) (by simpa using hl)
  have hc := baton em hm (h.down (a := u) hu.1.le (by omega)
    (show 4*(j-i) ≤ y by omega)) (by omega) ho hs' ht'
  change R (u+4*0) (u+4*(j-i)) at hc
  rw [← hz,show u+4*0 = u by ring] at hc
  have hd := w.left (show 0 ≤ y by omega) (by decide : (0:ℤ) < 2)
    (by omega) hr (show 0 < 1+2*(b-j) by omega) (by omega) (by omega)
  rw [show y-2*(1+2*(b-j)) = r+4*j by omega] at hd
  exact w.trans ha (w.trans hc hd)
termination_by y.toNat
decreasing_by omega

end Erdos195.Direction.Relay
