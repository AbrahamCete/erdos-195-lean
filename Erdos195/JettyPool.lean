import Erdos195.JettyShift

/-! # From avoidance on a thin tree to the full crossing price -/

namespace Erdos195.Jetty
open Erdos195.Span Reef Flare Tide Swell

variable {a : Guide 40} {p : Ranking} {x y m l r : ℤ}

private theorem child_desc (h : Desc (lane p r (2^40)) x y) :
    Desc p (r+2^40*x) (2^40*y) := by
  unfold Desc lane at *
  ring_nf at h ⊢
  exact h

theorem Dry.child (h : Dry p a (Q*l)) (hl : 8*Q ≤ l)
    (hr : 0 ≤ r) (hc : a.cost 40 r = 0) :
    Dry (lane p r Q) (shift a (dvd_refl 40) r odd_one) l := by
  refine ⟨Rill.laneInj h.inj _ (by decide),Rill.laneFree h.free _ _,hl,?_⟩
  intro i x z hz hb he hx ht hd
  simp only [shift,hc,Nat.sub_zero,mul_one] at he
  have H := h.still _ _ _ hz hb he
  rw [pow_add,mul_assoc] at H
  apply H _ _ (child_desc hd)
  · have := mul_le_mul_of_nonneg_left hx (by decide : (0:ℤ) ≤ Q)
    change -(2^600)*(Q*l) ≤ r+Q*x
    rw [mul_left_comm]
    exact this.trans (le_add_of_nonneg_left hr)
  · change Q*(2^i*z) ≤ 2^600*(Q*l)
    rw [mul_left_comm (2^600:ℤ)]
    exact mul_le_mul_of_nonneg_left ht (by decide)

/-- Every branch restarts with a new arbitrary budget of 2048 omissions. -/
theorem Dry.grove (ha : Rich a) (n : ℕ) (h : Dry p a (2^bits 64 n)) :
    Grove n p (2^bits 64 n) := by
  induction n generalizing p a with
  | zero => rw [Grove];exact h.purse
  | succ n ih =>
    rw [Grove]
    obtain ⟨F,hF,hc⟩ := ha.first
    refine ⟨h.purse,⟨_,rfl⟩,_,F,next_size 64 n,by positivity,hF,?_⟩
    intro r hr he i hi
    have hh := hc r hr he
    have hl : 8*Q ≤ (2:ℤ)^bits 64 n :=
      (show 8*Q ≤ (2:ℤ)^64 by decide).trans (pow_le_pow_right₀ (by decide)
        (by unfold bits;omega))
    have hj : a.cost 40 (i*2^bits 64 (n+1)+r) = 0 := by
      refine Eq.trans (a.congr (y := r) ?_) hh
      refine ⟨i*2^bits 64 n,?_⟩
      rw [next_size]
      change i*(Q*_)+r-r = Q*_
      ring
    have hv := h
    rw [next_size] at hv
    exact ih (ha.shifted (dvd_refl 40) _ odd_one)
      (hv.child hl (add_nonneg (mul_nonneg hi (by positivity)) (mem_row.mp hr).1) hj)

end Erdos195.Jetty
