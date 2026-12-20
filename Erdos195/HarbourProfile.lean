import Erdos195.HarbourGap

/-! # Outward crossings with arbitrary gaps between finite bands -/

namespace Erdos195.Harbour

open Ray Island

structure Profile (u g : ℕ → ℕ) (T : ℕ) (f : ℕ ≃ ℤ) (L U : ℕ → ℕ) : Prop where
  starts : f 0 = 0
  gap : T < L 0 ∧ ∀ i, L i ≤ U i ∧ U i + g (U i) < L (i+1)
  locate : ∀ {a b k}, Four f a b → Split k a b → ∃ j,
    Bounds (L j) (U j) a b ∧ L j ≤ k ∧ k ≤ U j ∧
    ((j%2 = 1 ∧ 0 < a ∧ a < b) ∨ (j%2 = 0 ∧ b < a ∧ a < 0)) ∧
    Stripe (L j) k b (2*b-a) ∧ Gap (L j) k a b ∧ u (2*(2*b-a).natAbs).log2 ≤ k
  five : ∀ n : ℕ, 5 ≤ n → ¬HasMonotoneAP f n

namespace Run

variable {u g : ℕ → ℕ} {T : ℕ} {p : Run u g T} {i j k : ℕ} {a b : ℤ}

theorem Survivor.out (h : p.Survivor i k a b) : Out a b :=
  h.outward.imp (fun ha => ha.2) (fun ha => ha.2)

theorem Survivor.locate (h : p.Survivor i k a b) :
    Bounds (p.R i).M (p.R i).top a b ∧ (p.R i).M ≤ k ∧ k ≤ (p.R i).top ∧
    Gap (p.R i).M k a b := by
  have hh := gaps h.out h.stripe h.crosses
  have hl := h.high
  unfold depth at hl
  have hu := p.shallow h.split h.first.le h.second
  have hv : 2^k < (b-a).natAbs := by
    have := hh.below
    have := hh.above
    rcases h.out with ha | ha <;> omega
  obtain ⟨q,hq,ho,he⟩ := Sieve.Road.odd_part h.split hv
  have hf := h.beyond
  have hb := p.cap h.second
  refine ⟨⟨?_,?_,?_,?_,k,q,by omega,hu.le,hq,ho,he⟩,by omega,hu.le,hh⟩ <;>
    unfold Inside Pier.top <;> rcases h.out with ha | ha <;> omega

theorem avoids {f : ℕ ≃ ℤ} (hf : p.deck.Orders f) (k : ℕ) (hk : 5 ≤ k) :
    ¬HasMonotoneAP f k := by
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
  apply no_five hf (a := a) (b := a+d)
  · unfold Four
    rw [show 2*(a+d)-a = a+2*d by omega,show 3*(a+d)-2*a = a+3*d by omega]
    exact ⟨h₁,h₂,h₃⟩
  · rw [show 2*(a+d)-a = a+2*d by omega]
    unfold Four
    rw [show 2*(a+2*d)-(a+d) = a+3*d by omega,show 3*(a+2*d)-2*(a+d) = a+4*d by omega]
    exact ⟨h₂,h₃,h₄⟩

theorem profile {f : ℕ ≃ ℤ} (hf : p.deck.Orders f) :
    Profile u g T f (fun j => (p.R (j+1)).M) (fun j => (p.R (j+1)).top) := by
  refine ⟨p.first_zero hf,⟨p.big 0,?_⟩,?_,avoids hf⟩
  · intro j
    have := (p.R (j+1)).enough
    have := (p.next (j+1)).1
    unfold Pier.top at *
    omega
  · intro a b k h s
    have hs := p.survivor hf h s
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hs.positive)
    rw [hj] at hs
    obtain ⟨hh,hl,hu,hg⟩ := hs.locate
    exact ⟨j,hh,hl,hu,by rcases hs.outward with ha | ha <;> omega,hs.stripe,hg,hs.charge⟩

end Run

theorem outward {u : ℕ → ℕ} (hm : Monotone u)
    (hd : ¬ Summable fun t => 1 / (2:ℝ)^(u t)) (T : ℕ) (g : ℕ → ℕ) :
    ∃ (f : ℕ ≃ ℤ) (L U : ℕ → ℕ), Profile u g T f L U := by
  obtain ⟨p⟩ := run ((free_iff u).mpr hd) hm T g
  obtain ⟨f,hf⟩ := p.deck.enumerate
  exact ⟨f,_,_,Run.profile hf⟩

end Erdos195.Harbour
