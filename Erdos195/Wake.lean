import Erdos195.WakePlateau

/-!
# Delayed packets, affine lattices and recurrent rank bounds
-/

namespace Erdos195.Wake
open Tide Finset

variable {p : Ranking}

/-- All three vertices can be required to lie beyond both cutoffs. -/
theorem delayed (hp : Function.Injective p) (h : Rich p) (M A T : ℕ) :
    ∃ j : ℕ, ∃ r : ℤ, ∃ E : Finset ℤ, M < E.card ∧
      (∀ x ∈ E, (A:ℤ) ≤ x ∧ x%(2^j) = r ∧ T ≤ p x ∧ T ≤ p (x+2^j) ∧
        T ≤ p (x+2*2^j)) ∧ Mono p (2^j) E ∧ DisjointAt (2^j) E := by
  obtain ⟨B,hB⟩ := radius hp T
  obtain ⟨j,r,E,he,hr,hm,hd⟩ := h M (A+B)
  refine ⟨j,r,E,he,?_,hm,hd⟩
  intro x hx
  obtain ⟨hl,hu⟩ := hr x hx
  have hh : 0 < (2:ℤ)^j := by positivity
  exact ⟨by omega,hu,hB _ (by omega),hB _ (by omega),hB _ (by omega)⟩

/-- A list of lattices may include arbitrary basepoints and both signs
of direction. The quiet window is shared by the entire list. -/
theorem lattice (hp : Function.Injective p) (h : FourFree p) (F : Finset (ℤ × ℤ))
    (hf : ∀ a ∈ F, a.2 ≠ 0) :
    (∃ a ∈ F, Rich (Beacon.line p a.1 a.2)) ∨
    (∀ b : ℕ, ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ J ≥ L, ∀ a ∈ F, ∀ k : ℕ,
      tower J 0 ≤ k → k < tower J 1 →
      early (Beacon.line p a.1 a.2) k (k^(2^b:ℕ)) < ε) := by
  classical
  let f := fun a : ℤ × ℤ => Beacon.line p a.1 a.2
  have hd : ∀ q ∈ F.image f, Function.Injective q ∧ RayFree q := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    exact ⟨Beacon.line_inj hp (hf a ha) _,fun x y _ _ => Beacon.line_free h _ _ x y⟩
  rcases dichotomy _ hd with ⟨q,hq,hr⟩ | he
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    exact .inl ⟨a,ha,hr⟩
  · right
    intro b ε hε L
    obtain ⟨J,hJ,hE⟩ := he b ε hε L
    exact ⟨J,hJ,fun a ha => hE (f a) (mem_image_of_mem f ha)⟩

/-- Even one sufficiently populated octave per large band suffices. -/
theorem frequent (hp : Function.Injective p) (h : RayFree p) (b L : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hf : ∀ J ≥ L, ∃ k : ℕ, tower J 0 ≤ k ∧ k < tower J 1 ∧
      ε ≤ early p k (k^(2^b:ℕ))) : Rich p := by
  classical
  have hh : ∀ q ∈ ({p} : Finset Ranking), Function.Injective q ∧ RayFree q := by
    simpa using And.intro hp h
  rcases dichotomy _ hh with ⟨q,hq,hr⟩|he
  · rwa [mem_singleton.mp hq] at hr
  · obtain ⟨J,hJ,hE⟩ := he b ε hε L
    obtain ⟨k,hl,hr,hh⟩ := hf J hJ
    exact (hh.not_gt (hE p (mem_singleton_self p) k hl hr)).elim

end Erdos195.Wake
