import Erdos195.SpanLink
import Erdos195.FlareWindow

/-! # Superquadratic reach from a clean corridor -/

namespace Erdos195.Span
open Flare Tide

variable {p : Ranking} {x O D L : ℤ} {n : ℕ}

theorem access (w : Run p O (n+2)) (h4 : Protected p O)
    (hk : Fare (2^n) L) (hd : D ≤ 2^n*L) : Access p O (n+2) D := by
  have hb (g : ℤ) (hg : g ≤ 18) : 64*(2*g*2^n) ≤ 1024*2^(n+2) := by
    rw [←mul_assoc,pow_add,show 1024*((2:ℤ)^n*2^2)=4096*2^n by ring]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have he : Dy (2^n) := ⟨n,rfl⟩
  exact ⟨w,fun hx hxy h he' hg hp hu =>
    arriving w.inj h4 w.band hx hxy (h.trans hd) he' hg hp (hb _ hu) he hk,
    fun hx hxy h he' hg hp hu =>
    leaving w.inj h4 w.band hx hxy (h.trans hd) he' hg hp (hb _ hu) he hk⟩

/-- Sufficient local tests, in the coordinates of the progression.
The first term of a forbidden fall may be in the buffer to the left. -/
theorem screen (hp : Function.Injective p) (h4 : FourFree p)
    (hk : Fare (2^n) L) (hd : D ≤ 2^n*L)
    (hc : ∀ a t : ℤ, x-57000*(4096*2^n) ≤ a → 0 < t → t ≤ 57000*(4096*2^n) →
      ¬ Desc p a t) : Access p (x-100) (n+2) D := by
  apply access _ (fun a b _ _ _ _ => h4 a b) hk hd
  have hl : Line (Earlier p) :=
    ⟨fun h => not_lt_of_gt h,fun h h' => lt_trans h h',
      fun h => lt_or_gt_of_ne (hp.ne h)⟩
  refine ⟨⟨hl,by positivity,?_⟩,hp⟩
  rw [show 1024*(2:ℤ)^(n+2)=4096*2^n by rw [pow_add];ring]
  have hs : (1:ℤ) ≤ 2^n := one_le_pow₀ (by decide)
  intro b hb
  refine ⟨hl,?_,?_⟩
  · intro a t ha ht ht' h₁ h₂
    exact hc a t (by omega) ht (by omega) ⟨h₁,h₂⟩
  · intro a t _ ht _
    exact Guard.rising (p := p) (a := a) (fun u _ => h4 a u) ht

end Erdos195.Span
