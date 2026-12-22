import Erdos195.SailAudit
import Erdos195.SurgePacket

/-! # Dense same-line packets, localized without losing the matched column -/

namespace Erdos195.Sail
open Chord Tide Surf Beacon Finset

/-- All starts share the sampled low j bits. We can pin an additional
b+2 bits (not prescribed ahead of time) and shrink the diameter as
well as retaining more than 2^b starts of one sign. -/
structure Cluster (p : Ranking) (m j b : ℕ) (u : ℤ) (E : Finset ℤ) : Prop where
  size : 2^b < E.card
  window : ∀ x ∈ E, Band (2^m) (9*2^m) x
  match_low : ∀ x ∈ E, 2^j ∣ x-u
  narrow : ∀ x ∈ E, ∀ y ∈ E, 2^b*(y-x) ≤ 2^m
  pin : ∀ x ∈ E, ∀ y ∈ E, 2^(j+b+2) ∣ y-x
  direction : Tide.Mono p (2^j) E

variable {m j b k : ℕ} {u x y : ℤ} {E : Finset ℤ} {p : Ranking}

theorem Cluster.disjoint (h : Cluster p m j b u E) : DisjointAt (2^j) E := by
  intro x hx y hy he
  have hd := Int.le_of_dvd (by omega) (h.pin x hx y hy)
  have hl := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega : j+2 ≤ j+b+2)
  rw [pow_add _ j 2] at hl
  have : (0:ℤ)<2^j := by positivity
  norm_num at hl;omega

private theorem squeeze (w : ∀ x ∈ E, Band (2^m) (9*2^m) x)
    (hs : 2^(b+4+(b+2)) ≤ E.card) :
    ∃ B ⊆ E, 2^(b+2) ≤ B.card ∧ ∀ x ∈ B, ∀ y ∈ B, 2^b*(y-x) ≤ 2^m := by
  let X : ℤ := 2^m
  have hp : 0 < X := by unfold X;positivity
  let f (z : ℤ) := (2^b*(z-X))/X
  have hf (x : ℤ) (h : x ∈ E) : 0 ≤ f x ∧ f x < 2^(b+4) := by
    obtain ⟨hl,hu⟩ : X ≤ x ∧ x ≤ 9*X := w x h
    refine ⟨Int.ediv_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hl)) hp.le,?_⟩
    apply (Int.ediv_lt_iff_lt_mul hp).mpr
    rw [pow_add]
    have := mul_le_mul_of_nonneg_left (show x-X ≤ 8*X by omega) (by positivity : (0:ℤ) ≤ 2^b)
    linarith [show (0:ℤ) < 2^b * X by positivity]
  obtain ⟨B,hb,hc,r,hr⟩ := Surge.slice E f _ _ hf hs
  refine ⟨B,hb,hc,fun x h₁ y h₂ => ?_⟩
  have hl : r*X ≤ 2^b*(x-X) := by
    rw [←hr x h₁]
    exact Int.ediv_mul_le _ hp.ne'
  have hu : 2^b*(y-X) < (r+1)*X :=
    (Int.ediv_lt_iff_lt_mul hp).mp ((hr y h₂).trans_lt (by omega))
  change 2^b*(y-x) ≤ X
  linarith

theorem gather (hp : Function.Injective p) (h : Pile (bank p m) j k u)
    (hk : b+2+(b+4+(b+2)) ≤ k) :
    ∃ E, Cluster p m j b u E := by
  obtain ⟨E,he,h⟩ := h
  let f (x : ℤ) := ((x-u)/2^j)%2^(b+2)
  have hf (x : ℤ) (_ : x ∈ E) : 0 ≤ f x ∧ f x < 2^(b+2) :=
    ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩
  obtain ⟨B,hb,hc,r,hr⟩ := Surge.slice E f _ _ hf
    ((Nat.pow_le_pow_right (by decide) hk).trans he)
  have hw (x : ℤ) (hx : x ∈ B) : Band (2^m) (9*2^m) x := (h x (hb hx)).1
  obtain ⟨F,hF,hs,hl⟩ := squeeze hw hc
  obtain ⟨G,hG,hm,hu⟩ := select_turns (p := p) hp F
    (fun x hx => (h x (hb (hF hx))).2.1) (by positivity : (0:ℤ)<2^j)
  have he' : G ⊆ B := fun _ hx => hF (hG hx)
  have hd (x : ℤ) (hx : x ∈ G) : 2^j ∣ x-u := (h x (hb (he' hx))).2.2
  refine ⟨G,?_,fun x hx => hw x (he' hx),hd,
    fun x hx y hy => hl x (hG hx) y (hG hy),?_,hm⟩
  · rw [pow_add] at hs
    have : 0 < (2:ℕ)^b := by positivity
    norm_num at hs;omega
  intro x hx y hy
  have heq : 2^(b+2) ∣ (y-u)/2^j-(x-u)/2^j :=
    Int.modEq_iff_dvd.mp ((hr x (he' hx)).trans (hr y (he' hy)).symm)
  have hh := mul_dvd_mul_left ((2:ℤ)^j) heq
  rw [mul_sub,Int.mul_ediv_cancel' (hd y hy),Int.mul_ediv_cancel' (hd x hx),
    sub_sub_sub_cancel_right,←pow_add,←Nat.add_assoc] at hh
  exact hh

end Erdos195.Sail
