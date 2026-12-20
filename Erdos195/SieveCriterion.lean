import Erdos195.SieveDescent
import Erdos195.SieveRank

/-!
# An exact criterion for finite saturation at a set of levels

Necessity only uses a finite seed on the right ray, only moves outward,
and never uses the additive offset. Sufficiency closes on both rays at
once, with an arbitrary offset. This equivalence is about the support
method, not a necessity statement for arbitrary permutations.
-/

namespace Erdos195.Sieve

open Filter Finset Ray

variable {D : Set ℕ} {e : Preference} {F : Set ℤ}

theorem obstruction (hc : Summable (fee D)) : ∃ M : ℕ, ∀ e F,
    (∀ x : ℤ, 0 ≤ x → x ≤ (M:ℤ) → x ∈ F) → Outward D e F → F.Infinite := by
  obtain ⟨l,hl⟩ := ((tendsto_sum_nat_add (fee D)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / 3 by norm_num))).exists
  let m := (mask D l).card
  refine ⟨5*2^l,?_⟩
  intro e F hs hout
  have hh : Summable (fun i => fee D (i+l)) := (summable_nat_add_iff l).mpr hc
  have small (n : ℕ) : 3 * ∑ i ∈ range n, fee D (i+l) < 1 := by
    have hu := hh.sum_le_tsum (range n) (fun _ _ => (fee_pos _ _).le)
    linarith
  have all (n : ℕ) : ∃ x, Block D e F (n+l) x ∧
      1 ≤ upper D e x (n+l) + 3 * ∑ i ∈ range n, fee D (i+l) := by
    induction n with
    | zero =>
      have h₂ : 0 < 2^m := by positivity
      obtain ⟨x,hx,hx',hf,he⟩ := lift_word D e l (2^m-1) (by change _ < 2^m; omega) 4
      have hx₀ : 0 ≤ x := le_trans (by positivity) hx
      have hxM : x ≤ ((5*2^l:ℕ):ℤ) := by push_cast; omega
      rw [zero_add,sum_range_zero]
      refine ⟨x,⟨hs x hx₀ hxM,hx,hx',hf⟩,?_⟩
      unfold upper
      rw [he,Nat.cast_sub (show 1 ≤ 2^m from h₂)]
      push_cast
      rw [sub_add_cancel,div_self (by positivity)]
      simp
    | succ n ih =>
      obtain ⟨x,b,hu⟩ := ih
      have hh := small (n+1)
      rw [sum_range_succ] at hh
      obtain ⟨y,hy,hw⟩ := b.advance hout (by linarith)
      rw [Nat.succ_add,sum_range_succ]
      exact ⟨y,hy,by linarith⟩
  intro hfin
  obtain ⟨B,hB⟩ := finite_bound hfin
  obtain ⟨x,hx,_⟩ := all B
  have h₀ := hB x hx.mem
  have h₁ := hx.lo
  have h₂ : ((B+l:ℕ):ℤ) < 2^(B+l) := by exact_mod_cast Nat.lt_two_pow_self (n := B+l)
  omega

/-- Weak one-ray descent is equivalent to the full reciprocal test. -/
theorem outward_iff (D : Set ℕ) (e : Preference) :
    (∀ M : ℕ, ∃ F : Set ℤ, F.Finite ∧
      (∀ x : ℤ, 0 ≤ x → x ≤ (M:ℤ) → x ∈ F) ∧ Outward D e F) ↔ Diverges D := by
  constructor
  · intro h hc
    obtain ⟨M,hm⟩ := obstruction hc
    obtain ⟨F,hF,hs,ho⟩ := h M
    exact hm e F hs ho hF
  · intro h M
    obtain ⟨N,hN⟩ := h.spill (paid D (floor₀ M) + 1)
    let F := {x : ℤ | 0 ≤ x ∧ Accepted D M e x}
    refine ⟨F,?_,?_,?_⟩
    · apply (Set.finite_Icc (0:ℤ) (2^N)).subset
      rintro x ⟨hx,hh⟩
      have hu : (x.natAbs:ℤ) ≤ 2^N := by exact_mod_cast hh.bound hN
      exact ⟨hx,by omega⟩
    · intro x hx hu
      exact ⟨hx,accept_small (by omega)⟩
    · rintro x ⟨hx,hh⟩ y hy hu k hk s ho
      exact ⟨by omega,hh.close (by omega) s hk ho⟩

end Erdos195.Sieve
