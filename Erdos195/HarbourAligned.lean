import Erdos195.HarbourRail

/-! # The outward construction has arbitrarily large positive blocks -/

namespace Erdos195.Harbour.Run

open Sieve Ray Island

variable {u g : ℕ → ℕ} {T : ℕ} {p : Run u g T} {i : ℕ} {f : ℕ ≃ ℤ}

theorem rail (hf : p.deck.Orders f) (hi : (i+1)%2 = 0) :
    Rail f (p.R i).C (p.R (i+1)).C (p.R (i+1)).q (p.R (i+1)).F := by
  refine ⟨(finite_box (p.R (i+1)).C).subset (fun _ hx => (p.R (i+1)).bound _ hx),
    (p.R (i+1)).bound,?_,?_,?_,?_⟩
  · intro x hx y hy hx' hy' ho
    exact in_order hf (row_mem hi hx hx') (row_mem hi hy hy') ho
  · intro x hx y hy hx' _ _
    apply from_pos hf
    exact Prod.Lex.lt_iff.mpr (.inl ((row_mem hi hx hx').trans_lt (beyond hy)))
  · intro y hy x hx hxy ho
    obtain ⟨k,s⟩ := split_exists (ne_of_lt hxy)
    exact (p.R (i+1)).down _ hy _ ⟨k,s,ho,by omega,.inr
      (.inr ⟨Set.mem_univ _,.inl (stable_of_abs (by omega))⟩)⟩
  · intro x hx y hy hx' hxy hu ho
    have h₁ := p.same (beyond hx) (by unfold Near; omega) (by simp [Face,hi]; omega)
    have h₂ := p.same (beyond hy) (by unfold Near; omega) (by simp [Face,hi]; omega)
    obtain ⟨k,s⟩ := split_exists (ne_of_lt hxy)
    have hk : k < (p.R (i+1)).top := s.low
      (lt_trans (by unfold Pier.top; omega) Nat.lt_two_pow_self)
    exact in_order hf h₁ h₂ ((s.congr (p.cycle hk)).mpr ho)

theorem aligned (hf : p.deck.Orders f) : Aligned f := by
  intro K
  let i := 2*K+1
  refine ⟨_,_,_,_,rail hf (i := i) (by unfold i; omega),?_⟩
  intro x hx hx'
  have hg := (p.next i).1
  have hh := Nat.mul_le_mul_right ((p.R i).C+1) (show K ≤ i+10 by unfold i; omega)
  exact (p.R (i+1)).cover (show x.natAbs ≤ 5*(p.R (i+1)).M by omega)

end Erdos195.Harbour.Run
