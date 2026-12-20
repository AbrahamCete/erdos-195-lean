import Erdos195.DeckPins

/-!
# An endpoint-to-endpoint comparison

All hypotheses on the order at individual meshes are in the interior.
Both endpoints of the resulting comparison may be right on the boundary.
-/

namespace Erdos195.Direction.Deck

variable {R : RelationZ} {L H q g x y : ℤ}

private theorem factor (h : 2*q ∣ g) : 2*q ∣ 2*(2*g) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨4*i,by rw [hi]; ring⟩

/-- At the deeper split the right endpoint is again slow. -/
theorem far (w : Deck R L H) (hq : 0 < q) (hg : 0 < g) (hu : g ≤ 64)
    (hd : 2*q ∣ g) (hx : L ≤ x) (hy : y ≤ H) (hxy : 100*buffer ≤ y-x)
    (e : Across q x y) (hf : Hot R L H x q) (hs : Hot R L H (y-g) g) : R x y := by
  have hh := buffer_large
  obtain ⟨a,b,ha,ha',hb,hb',hc,he,hf',h₁,h₂⟩ :=
    w.relay hg hu y ((2*x+y)/3) ((x+2*y)/3)
  obtain ⟨ea,eb⟩ := wires hd e hc he
  have pin : R x a := by
    obtain ⟨z,hz,hz',hr⟩ := h₁.incoming
    exact w.enter hq hx (by omega) (by omega) (by omega) ea hf
      (dvd_trans (factor hd) hz) hz' hr
  have mid : R a b := by
    obtain ⟨z,hz,hz',hr⟩ := h₂.incoming
    exact w.front (by omega : 0 < 2*g) (by unfold Inside; omega) (by unfold Inside; omega)
      (by omega) he hf' hz (by omega) hr
  have last : R b y := by
    obtain ⟨z,hz,hz',hr⟩ := h₂.outgoing
    have hh' : 2*g ∣ b-(y-g) := by
      obtain ⟨i,hi⟩ := eb
      exact ⟨-i,by rw [mul_neg,← hi]; ring⟩
    exact w.leave hg hy (by omega) (by omega) (by omega) eb (hs.move hh')
      (dvd_trans (show 2*g ∣ 2*(2*g) from ⟨2,by ring⟩) hz) hz' hr
  exact w.trans pin (w.trans mid last)

/-- Dual: at the deeper split the left endpoint is again fast. -/
theorem far_left (w : Deck R L H) (hq : 0 < q) (hg : 0 < g) (hu : g ≤ 64)
    (hd : 2*q ∣ g) (hx : L ≤ x) (hy : y ≤ H) (hxy : 100*buffer ≤ y-x)
    (e : Across q x y) (hf : Hot R L H x q) (hs : Hot R L H x g) : R x y := by
  have hf' : Hot (fun a b => R (-b) (-a)) (-H) (-L) (-y) q := by
    apply hf.dual.move
    obtain ⟨i,hi⟩ := e
    exact ⟨-i,by rw [mul_neg,← hi]; ring⟩
  have h : Across q (-y) (-x) := by unfold Across; rwa [show -x- -y-q = y-x-q by ring]
  simpa using w.dual.far hq hg hu hd (by omega) (by omega) (by omega) h hf' hs.dual

end Erdos195.Direction.Deck
