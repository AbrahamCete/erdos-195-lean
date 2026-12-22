import Erdos195.SurgeCompass

/-!
# Each end of a long inversion is pinned in the dyadic tree

Two inversions may occur arbitrarily far apart and at unrelated scales.
At any fixed ratio their two first coordinates must agree modulo every
prescribed power of two, and so must the two second coordinates.
-/

namespace Erdos195.Surge
open Beacon Chord

variable {p : Ranking} {j D B x y : ℤ}

structure Clash (p : Ranking) (j D B x y : ℤ) : Prop where
  left : B ≤ x
  right : B ≤ y
  range : |y-x| ≤ D*min x y
  fast : x%2 = j
  slow : y%2 ≠ j
  inversion : p y < p x

theorem Clash.lower {A : ℤ} (h : Clash p j D B x y) (ha : A ≤ B) :
    Clash p j D A x y :=
  { h with left := ha.trans h.left, right := ha.trans h.right }

theorem extreme (hp : Function.Injective p) (h : Cadence p)
    (hj : Phase p j) (hd : 1 ≤ D) (i : ℕ) (hi : 0 < i) :
    ∃ B : ℤ, ∀ x y, Clash p j D B x y →
      ¬Fast p (2^i) x ∧ Fast p (2^i) y := by
  obtain ⟨A,ha⟩ := hj.eventual
  obtain ⟨T,_,ht⟩ := h.span hp i hi D hd
  refine ⟨max A T,fun x y e => ?_⟩
  have hx := e.left
  have hy := e.right
  have hf := e.fast
  have hs := e.slow
  have hn := mt (ht x y (by omega) (by omega) e.range (by omega)
    ((ha x (by omega)).mpr hf)) e.inversion.not_gt
  exact ⟨fun f => hn (.inl f),of_not_not fun g => hn (.inr g)⟩

private theorem pin {T C : ℤ} {i : ℕ} (ht : Tone p (2^i) T C)
    (hx : T ≤ x) (hy : T ≤ y) (h : (2:ℤ)^i ∣ y-x)
    (he : Fast p (2^i) x ↔ Fast p (2^i) y) : (2:ℤ)^(i+1) ∣ y-x := by
  obtain ⟨z,hz⟩ := h
  have even : z%2 = 0 := by
    by_contra hn
    have := ht.swap hx hy (z := z) (by omega) (by omega)
    tauto
  refine ⟨z/2,?_⟩
  rw [pow_succ,mul_assoc,show 2*(z/2) = z by omega]
  exact hz

/-- All surviving opposite-bit inversions pass through one pair of
residue classes at every fixed depth. The bound is uniform over pairs. -/
theorem tips (hp : Function.Injective p) (h : Cadence p)
    (hj : Phase p j) (hd : 1 ≤ D) (n : ℕ) :
    ∃ B : ℤ, 1 ≤ B ∧ ∀ x y a b, Clash p j D B x y → Clash p j D B a b →
      (2:ℤ)^(n+1) ∣ a-x ∧ (2:ℤ)^(n+1) ∣ b-y := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,fun x y a b e f => ?_⟩
    have := e.fast
    have := f.fast
    have := e.slow
    have := f.slow
    norm_num
    omega
  | succ n ih =>
    obtain ⟨B,hb,hr⟩ := ih
    obtain ⟨S,hs⟩ := extreme hp h hj hd (n+1) (by omega)
    obtain ⟨C,_,roll⟩ := h
    obtain ⟨T,ht⟩ := roll (n+1)
    refine ⟨max B (max S T),by omega,fun x y a b e f => ?_⟩
    obtain ⟨ex,ey⟩ := hr x y a b (e.lower (by omega)) (f.lower (by omega))
    obtain ⟨nx,fy⟩ := hs x y (e.lower (by omega))
    obtain ⟨na,fb⟩ := hs a b (f.lower (by omega))
    have := e.left
    have := e.right
    have := f.left
    have := f.right
    exact ⟨pin (ht _ le_rfl) (by omega) (by omega) ex (iff_of_false nx na),
      pin (ht _ le_rfl) (by omega) (by omega) ey (iff_of_true fy fb)⟩

end Erdos195.Surge
