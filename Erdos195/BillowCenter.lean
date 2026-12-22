import Erdos195.BillowFleet

/-!
# A single focus with simultaneous bounds down to the square-root scale

P is the zoom. At resolution L = X/P the available cyclic shifts run
through H = X/(64 P² B). There is no need to change the focus or the
time cut when P changes or when vertices are discarded.
-/

namespace Erdos195.Billow

open Outward Finset

variable {p : Ranking} {k b j z T X B : ℕ}

structure Center (w : ℕ → ℕ) (X z B : ℕ) : Prop where
  lower : 2*X ≤ z
  upper : z < 8*X
  run : ∀ j : ℕ, 20 ≤ j → 64 * (2^j)^2 * B ≤ X →
    ∃ L H : ℕ, 2^j * L = X ∧ 64 * 2^j * B * H = L ∧ 0 < H ∧
      Service w X z L (2^j) B H

variable {w : ℕ → ℕ}

/-- At any resolution, delete sites anywhere in the ray.
Every remaining pack has all its vertices in the shrinking window. -/
theorem Center.fleet (c : Center w X z B)
    (hj : 20 ≤ j) (hs : 64 * (2^j)^2 * B ≤ X)
    (E : Finset ℕ) (he : 2^32 * (2^j)^3 * B^2 * E.card ≤ X) :
    ∃ L H : ℕ, 2^j * L = X ∧ 64 * 2^j * B * H = L ∧ 0 < H ∧
      Fleet w X z L (2^j) B H E := by
  obtain ⟨L,H,e,f,hp,s⟩ := c.run j hj hs
  have x := c.lower
  have y := c.upper
  have bp : 0 < B := by
    by_contra! h
    rw [show B = 0 by omega, mul_zero,zero_mul] at f
    rw [← f,mul_zero] at e
    omega
  exact ⟨L,H,e,f,hp,s.fleet (by positivity) f e he⟩

private theorem scale (hs : 64 * (2^j)^2 * 2^b ≤ 2^k) :
    ∃ l H : ℕ, 2^j * 2^l = 2^k ∧ 64 * 2^j * 2^b * H = 2^l ∧ 0 < H := by
  have h : 6+j+j+b ≤ k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add,pow_add,pow_add]
    simpa only [sq,← mul_assoc,show (2:ℕ)^6 = 64 by decide] using hs
  refine ⟨k-j,2^(k-(6+j+j+b)),?_,?_,by positivity⟩
  · rw [← pow_add,show j+(k-j) = k by omega]
  · rw [show 64 = (2:ℕ)^6 by decide,← pow_add,← pow_add,← pow_add]
    congr 1
    omega

theorem Dip.center (h : Dip p T (2^k) (2^b) z) (hp : Function.Injective p)
    (against : Against p) : Center (fun i => p i) (2^k) z (2^b) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro j hj hs
  obtain ⟨l,H,e,f,pos⟩ := scale hs
  obtain ⟨a,la,ua,az,ze,drop⟩ := h.2.2 j l e
  have small : 1048576 * 2^l ≤ 2^k := by
    rw [← e]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  have frame : Frame (2^k) a z (2^l) := ⟨la,ua,az,ze,small⟩
  refine ⟨2^l,H,e,f,pos,?_⟩
  exact fun _ hu hu' => frame.service hp against drop
    (j := 6+j+b) (by rw [pow_add,pow_add]; rfl) f e (by positivity) hu hu'

end Erdos195.Billow
