import Erdos195.JettyMeter
import Erdos195.JettyBridge

/-! # The sub-square-root test cannot fail on both sides of the thin tree -/

namespace Erdos195.Jetty
open Branch Swell Tide Beacon

/-- The extra 700 bits cover alignment, the bounded alphabet and the
margins in the local strip argument. -/
def bound := cap boost + 700

structure Blank (p : Ranking) (a : Reef.Guide 40) (L : ℕ) : Prop where
  inj : Function.Injective p
  free : FourFree p
  still : ∀ (k : ℕ) (x z : ℤ), 0 < z → z ≤ 2^700 → a.cost k x ≤ bound →
    (L:ℤ)*gear k*(z*2^k) ≤ x → ¬Desc p x (z*2^k)

variable {a : Reef.Guide 40} {p : Ranking} {x r : ℤ} {L k u : ℕ}

theorem Blank.opening (h : Blank p a L) (hr : a.cost k r ≤ cap boost+3)
    (hu : minimum 64 700 L k ≤ u) (hx : 2^(size*u) ≤ 2^k*x+r) :
    Desk (zoom p k r) a k r (x-100) (batch*(u+1)+1) (cap boost) := by
  refine ⟨zoom_inj h.inj _ _,Surge.affine_free h.free _ _,hr,?_⟩
  intro i y z hy hz hb hi hc hd
  apply h.still _ _ _ hz hb hc (cover hu hx hy hz hb hi)
  unfold Desc zoom at hd
  unfold Desc
  rw [pow_add]
  ring_nf at hd ⊢
  exact hd

theorem Blank.account (h : Blank p a L) (ha : Rich a) :
    Shoal.Local p (meter 64 700 L) (a.charge (cap boost)) := by
  refine ⟨h.inj,h.free,a.charge_nonneg _,a.charge_weak _,?_⟩
  intro k r x hw hx
  obtain ⟨u,hu,hl,hg⟩ := afford hx
  let X := 2^k*x+r
  have hc : 6*X ≤ 2^k*↑(6*X.toNat:ℕ) := by
    refine le_trans ?_ (le_mul_of_one_le_left (Int.natCast_nonneg _) (one_le_pow₀ (by decide)))
    omega
  have w := h.opening (a.charge_paid k r hw) hu hl
  exact ⟨_,hc,w.ticket ha (range_width 64 u hg)⟩

theorem Rich.reverse (ha : Rich a) : Rich a.rev := by
  intro k r z hk hz
  obtain ⟨F,hF,h⟩ := ha k (-r) (-z) hk hz.neg
  refine ⟨F,hF,?_⟩
  intro i hi he
  simp only [Reef.Guide.rev]
  rw [show -(r+2^k*z*i) = -r+2^k*(-z)*i by ring]
  exact h i hi he

theorem clash (ha : Rich a) (e : Blank p a L) (w : Blank (rev p) a.rev L) : False :=
  (rate 64 700 L).overrun a le_rfl (e.account ha) (w.account ha.reverse)

end Erdos195.Jetty
