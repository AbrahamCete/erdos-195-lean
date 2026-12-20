import Erdos195.SievePromotion

/-!
# Complete prescribed levels and arbitrarily separated exceptions

The same enumeration excludes every odd part on all prescribed levels,
every pure power of two as a step, and every progression of length five.
All remaining fours are confined to finite separated bands in coordinates
and valuation simultaneously.
-/

namespace Erdos195

open Island Ray

namespace Sieve

structure Profile (D : Set ℕ) (T : ℕ) (g L U : ℕ → ℕ) (f : ℕ ≃ ℤ) : Prop where
  starts : f 0 = 0
  gap : T < L 0 ∧ ∀ i, L i ≤ U i ∧ U i + g (U i) < L (i+1)
  avoids : ∀ a b, Four f a b → ∀ k ∈ D, ¬Split k a b
  locate : ∀ {a b}, Four f a b → ∃ i, Bounds (L i) (U i) a b ∧
    ((i%2 = 0 ∧ 0 < b ∧ 2*b-a < 0) ∨ (i%2 = 1 ∧ b < 0 ∧ 0 < 2*b-a))

theorem Profile.no_five {f : ℕ ≃ ℤ} {D : Set ℕ} {T : ℕ} {g L U : ℕ → ℕ}
    (p : Profile D T g L U f) (k : ℕ) (hk : 5 ≤ k) : ¬ HasMonotoneAP f k := by
  rintro ⟨l,hap,hp⟩
  obtain ⟨hl, a, d, he⟩ := signed_ap hap
  rw [List.length_map] at hl
  have h (i j : ℕ) (hij : i < j) (hj : j ≤ 4) :
      f.symm (a+i*d) < f.symm (a+j*d) := by
    rw [← he i (by simp; omega), ← he j (by simp; omega), List.getElem_map, List.getElem_map,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact List.pairwise_iff_getElem.mp hp i j (by omega) (by omega) hij
  have h₁ := h 0 1 (by decide) (by decide)
  have h₂ := h 1 2 (by decide) (by decide)
  have h₃ := h 2 3 (by decide) (by decide)
  have h₄ := h 3 4 (by decide) (by decide)
  norm_num at h₁ h₂ h₃ h₄
  have hu := p.locate (a := a) (b := a+d) (by
    unfold Four
    rw [show 2*(a+d)-a = a+2*d by omega,show 3*(a+d)-2*a = a+3*d by omega]
    exact ⟨h₁,h₂,h₃⟩)
  have hv := p.locate (a := a+d) (b := a+2*d) (by
    unfold Four
    rw [show 2*(a+2*d)-(a+d) = a+3*d by omega,show 3*(a+2*d)-2*(a+d) = a+4*d by omega]
    exact ⟨h₂,h₃,h₄⟩)
  obtain ⟨_,_,hu⟩ := hu
  obtain ⟨_,_,hv⟩ := hv
  omega

end Sieve

theorem sieved_islands (D : Set ℕ) (H : Sieve.Diverges D) (T : ℕ) (g : ℕ → ℕ) :
    ∃ (f : ℕ ≃ ℤ) (L U : ℕ → ℕ), Sieve.Profile D T g L U f ∧
      ∀ m : ℕ, 5 ≤ m → ¬ HasMonotoneAP f m := by
  obtain ⟨p,hp,hm,hl,hu⟩ := H.road T g
  obtain ⟨f,hf⟩ := p.deck.enumerate
  let L (i : ℕ) := (p.R i).L
  let U (i : ℕ) := (p.R i).top
  have hh : Sieve.Profile D T g L U f := {
    starts := p.first_zero hf
    gap := ⟨hl,fun i => ⟨by
      have := (p.R i).gap
      unfold L U Sieve.Row.top
      omega,hu i⟩⟩
    avoids := fun _ _ h _ hk s => p.avoids hp hf h s hk
    locate := fun h => p.locate hm hf h
  }
  exact ⟨f,L,U,hh,hh.no_five⟩

end Erdos195
