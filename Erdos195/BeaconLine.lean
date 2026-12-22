import Erdos195.BeaconSwitch

/-! # The single switch on all sufficiently large odd lines -/

namespace Erdos195.Beacon
open Chord

variable {p : Ranking} {x y j b d r : ℤ} {K : ℕ}

theorem Compass.far (h : Compass p) (f : Phase p j) (hd : 0 < d) (ho : d%2 = 1) :
    ∃ B : ℤ, ∀ x, B ≤ x → Match p j d x := by
  obtain ⟨A,_,ha⟩ := h.inner 1 le_rfl
  obtain ⟨T,ht⟩ := f.eventual
  have := f.bit
  refine ⟨max T (A+2*d),fun x hx => ?_⟩
  have iff' : p x < p (x+d) ↔ x%2=j := by
    constructor
    · intro he
      by_contra hn
      apply he.not_ge
      apply le_of_lt
      apply ha (x+d) x (by omega) (by omega) _ (by omega) ((ht _ (by omega)).mpr (by omega))
      rw [abs_eq_max_neg,one_mul]; omega
    · intro he
      apply ha x (x+d) (by omega) (by omega) _ (by omega) ((ht _ (by omega)).mpr he)
      rw [abs_eq_max_neg,one_mul]; omega
  exact iff'

theorem Compass.runs (h : Compass p) (f : Phase p j) (hd : 0 < d) (ho : d%2 = 1)
    (r : ℤ) : Runs (fun i => Match p j d (d*i+r)) := by
  obtain ⟨k,g⟩ := h.rev.phase
  have ne : j ≠ k := fun he => h.opposed f (he.symm ▸ g)
  obtain ⟨A,ha⟩ := h.far f hd ho
  obtain ⟨B,hb⟩ := h.rev.far g hd ho
  have := f.bit
  have := g.bit
  constructor
  · intro a
    let l := min (min a (-B-r-d)) 0
    have h₀ : d*l ≤ l := by nlinarith [show l ≤ 0 by unfold l; omega]
    refine ⟨l,by unfold l; omega,?_⟩
    have hu := hb (-(d*l+r+d)) (by unfold l at *; omega)
    have hne := h.inj.ne (show d*l+r ≠ d*l+r+d by omega)
    unfold Match Fast Beacon.rev at hu
    rw [neg_neg,show -(-(d*l+r+d)+d)=d*l+r by omega] at hu
    unfold Match Fast
    omega
  · intro a
    let u := max (max a (A-r)) 0
    have h₀ : u ≤ d*u := le_mul_of_one_le_left (by unfold u; omega) hd
    exact ⟨u,by unfold u; omega,ha _ (by unfold u at *; omega)⟩

/-- At opposite ends of a line the phase is different. If the
orientation tests hold there can be no backwards switch in between. -/
theorem Compass.climbs_of (h : Compass p) (f : Phase p j) (ho : d%2=1)
    (up : ∀ b, p (b-d) < p b → p b < p (b+d) → b%2=j)
    (down : ∀ b, p (b+d) < p b → p b < p (b-d) → b%2=1-j) (r : ℤ) :
    Climbs (fun i => Match p j d (d*i+r)) := by
  intro i
  dsimp only
  rw [show d*(i+1)+r=d*i+r+d by ring]
  let b := d*i+r+d
  have := f.bit
  have u := up b
  have v := down b
  have h₀ : p (b-d) ≠ p b := h.inj.ne (by omega)
  have h₁ : p b ≠ p (b+d) := h.inj.ne (by omega)
  rw [show d*i+r=b-d by unfold b; omega]
  unfold Match Fast
  rw [sub_add_cancel]
  omega

theorem Compass.single (h : Compass p) :
    ∃ B : ℤ, 1 ≤ B ∧ ∀ d : ℤ, B ≤ d → d%2=1 → ∀ r : ℤ, ∃! i, Turn (line p r d) 1 i := by
  obtain ⟨j,f⟩ := h.phase
  obtain ⟨k,g⟩ := h.rev.phase
  have ne : j ≠ k := fun he => h.opposed f (he.symm ▸ g)
  obtain ⟨A,hA,ha⟩ := h.oriented f
  obtain ⟨B,_,hb⟩ := h.rev.oriented g
  have := f.bit
  have := g.bit
  refine ⟨max A B,by omega,fun d hd ho r => ?_⟩
  apply (h.runs f (by omega) ho r).single (cross_iff f.bit ho _ _)
  apply Compass.climbs_of h f ho (fun b => ha b d (by omega) ho (.inl (by omega))) _ r
  intro b h₁ h₂
  have hh := hb (-b) d (by omega) ho (.inl (by omega))
  unfold Beacon.rev at hh
  rw [neg_neg,show -(-b-d)=b+d by omega,show -(-b+d)=b-d by omega] at hh
  have := hh h₁ h₂
  omega

theorem Budget.far (h : Budget p K) (f : Phase p j) (hd : 0 < d) (ho : d%2 = 1) :
    ∃ B : ℤ, ∀ x, B ≤ x → Match p j d x :=
  Compass.far h.compass f hd ho

theorem Budget.runs (h : Budget p K) (f : Phase p j) (hd : 0 < d) (ho : d%2 = 1)
    (r : ℤ) : Runs (fun i => Match p j d (d*i+r)) :=
  Compass.runs h.compass f hd ho r

theorem climbs_of (h : Budget p K) (f : Phase p j) (ho : d%2=1)
    (up : ∀ b, p (b-d) < p b → p b < p (b+d) → b%2=j)
    (down : ∀ b, p (b+d) < p b → p b < p (b-d) → b%2=1-j) (r : ℤ) :
    Climbs (fun i => Match p j d (d*i+r)) :=
  Compass.climbs_of h.compass f ho up down r

theorem Budget.single (h : Budget p K) :
    ∃ B : ℤ, 1 ≤ B ∧ ∀ d : ℤ, B ≤ d → d%2=1 → ∀ r : ℤ, ∃! i, Turn (line p r d) 1 i :=
  Compass.single h.compass

end Erdos195.Beacon
