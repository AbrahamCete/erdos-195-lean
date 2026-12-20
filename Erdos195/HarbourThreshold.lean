import Erdos195.HarbourMissing

/-! # The same reciprocal threshold, even if a bounded multiple of the
target number of failures is permitted at every single third term -/

namespace Erdos195.Harbour

open Sieve Ray Finset

variable {A : Angle} {V C : ℕ} {D : Set ℕ} {u : ℕ → ℕ} {e : Preference} {F : Set ℤ}

theorem packet (b : ℤ) (l n : ℕ) :
    ∃ s : Finset ℤ, s.card = n ∧ ∀ z ∈ s, ∃ j : ℕ, j < n ∧ z = b+2^l*j := by
  let f (j : ℕ) := b+2^l*j
  have hi : Function.Injective f := by
    intro i j hh
    have := mul_left_cancel₀ (show (2:ℤ)^l ≠ 0 by positivity) (add_left_cancel hh)
    exact_mod_cast this
  refine ⟨(range n).image f,by rw [card_image_of_injective _ hi,card_range],?_⟩
  intro z hz
  obtain ⟨j,hj,h⟩ := mem_image.mp hz
  exact ⟨j,mem_range.mp hj,h.symm⟩

theorem Burst.large (h : Burst A V C D u e F) : ¬Small A V C D u e F := by
  obtain ⟨c,b,k,l,n,hc,_,_,hn,ha⟩ := h
  obtain ⟨s,hs,hb⟩ := packet b l n
  intro hh
  apply (not_lt.mpr (hh c (by omega) s ?_))
  · rwa [hs]
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := hb z hz
    exact ⟨k,ha j hj⟩

theorem small_iff (hm : Monotone u) (hu : ∀ t, u t ≤ t)
    (A : Angle) (V : ℕ) (D : Set ℕ) (e : Preference) :
    (∃ C : ℕ, ∀ M : ℕ, ∃ F : Set ℤ, F.Finite ∧ Core F M ∧ Small A V C D u e F) ↔
      Free D u := by
  constructor
  · rintro ⟨C,h⟩ hs
    obtain ⟨M,hM⟩ := burst hm hu hs A V C
    obtain ⟨F,hF,hc,hf⟩ := h M
    exact (hM e F hF hc).large hf
  · intro hd
    refine ⟨1,?_⟩
    intro M
    obtain ⟨F,hF,hc,ht⟩ := thin hm hd A V M e
    exact ⟨F,hF,hc,ht.small⟩

theorem thin_iff (hm : Monotone u) (hu : ∀ t, u t ≤ t)
    (A : Angle) (V : ℕ) (D : Set ℕ) (e : Preference) :
    (∀ M : ℕ, ∃ F : Set ℤ, F.Finite ∧ Core F M ∧ Thin A V D u e F) ↔ Free D u := by
  constructor
  · intro h
    apply (small_iff hm hu A V D e).mp
    refine ⟨1,?_⟩
    intro M
    obtain ⟨F,hF,hc,ht⟩ := h M
    exact ⟨F,hF,hc,ht.small⟩
  · exact fun hd M => thin hm hd A V M e

/-- Only both-present, strictly positive, reflected pairs in a prescribed
slot are tested; the result is still exactly the full reciprocal test. -/
theorem reflection_iff (A : Angle) (V : ℕ) (D : Set ℕ) (e : Preference) :
    (∀ M : ℕ, ∃ F : Set ℤ, F.Finite ∧ Core F M ∧
      ∀ k b c, ¬Leak A V D e F k b c) ↔ Diverges D := by
  have hh (F : Set ℤ) : (∀ k b c, ¬Leak A V D e F k b c) ↔ Thin A V D id e F := by
    constructor
    · exact fun h k b c hl => False.elim (h k b c hl)
    · exact fun h k b c hl => (not_lt.mpr (h k b c hl)) hl.early
  simp_rw [hh]
  exact thin_iff monotone_id (fun _ => le_rfl) _ _ _ _

end Erdos195.Harbour
