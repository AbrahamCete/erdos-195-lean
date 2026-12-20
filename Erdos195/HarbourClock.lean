import Erdos195.HarbourRows

/-! # The row clock, including the first-appearance order -/

namespace Erdos195.Harbour.Run

open Sieve Ray Island

variable {u g : ℕ → ℕ} {T : ℕ} (p : Run u g T)
  {i j k : ℕ} {a b c d x y : ℤ}

theorem growth (i : ℕ) : 10*((p.R i).C+1) < (p.R (i+1)).M := by
  have := (p.next i).1
  unfold Pier.top at this
  omega

theorem inc : StrictMono fun j => (p.R j).M := strictMono_nat_of_lt_succ fun i => by
  have := p.growth i
  have := (p.R i).enough
  omega

def S (i : ℕ) := {x : ℤ | Face i x ∧ x ∈ (p.R i).F}

theorem cover (hf : Face i x) (hs : x.natAbs ≤ 5*(p.R i).M) : x ∈ p.S i :=
  ⟨hf,(p.R i).cover hs⟩

noncomputable def deck : Deck where
  S := p.S
  q i := (p.R i).q
  finite i := (finite_box (p.R i).C).subset (fun _ hx => (p.R i).bound _ hx.2)
  cover x := by
    let i := x.natAbs
    have hu : i ≤ (p.R i).M := p.inc.id_le _
    have ht : i+1 ≤ (p.R (i+1)).M := p.inc.id_le _
    by_cases h : Face i x
    · exact ⟨i,p.cover h (by unfold i at *; omega)⟩
    · exact ⟨i+1,p.cover (opp_step h) (by unfold i at *; omega)⟩

noncomputable abbrev stage := p.deck.stage
noncomputable abbrev pos := p.deck.pos

theorem on_row (hx : p.stage x = i) : x ∈ p.S i := by subst i; exact p.deck.here x

theorem side (hx : p.stage x = i) : Face i x := (p.on_row hx).1

theorem cap (hx : p.stage x = i) : x.natAbs ≤ (p.R i).C :=
  (p.R i).bound _ (p.on_row hx).2

theorem axis : p.stage 0 = 0 := Nat.eq_zero_of_le_zero
  (p.deck.first (i := 0) (p.cover (by simp [Face]) (by simp)))

theorem only_zero (hx : p.stage x = 0) : x = 0 := by
  have := p.cap hx
  have := p.start
  omega

theorem first_zero {f : ℕ ≃ ℤ} (hf : p.deck.Orders f) : f 0 = 0 := by
  by_contra hn
  have hn' : 0 < f.symm 0 := Nat.pos_of_ne_zero (fun he => hn (by
    simpa using congrArg f he.symm))
  have ho : p.pos (f 0) < p.pos 0 := hf _ _ (by rw [Equiv.symm_apply_apply]; exact hn')
  exact hn (p.only_zero (Nat.eq_zero_of_le_zero ((p.deck.mono ho).trans p.axis.le)))

theorem old (hx : p.stage x < i) : x.natAbs ≤ (p.R i).M := by
  have hh : (p.R (p.stage x+1)).M ≤ (p.R i).M := p.inc.monotone hx
  have := p.growth (p.stage x)
  have := p.cap (x := x) rfl
  omega

theorem small (hx : p.stage x ≤ i) : x.natAbs ≤ (p.R i).C := by
  rcases lt_or_eq_of_le hx with h | h
  · exact (p.old h).trans (p.R i).enough
  · exact p.cap h

theorem shallow (s : Split k a b) (ha : p.stage a ≤ i) (hb : p.stage b = i) :
    k < (p.R i).top := by
  apply s.low
  exact lt_trans (by
    have := p.small ha
    have := p.cap hb
    unfold Pier.top
    omega) Nat.lt_two_pow_self

theorem tick (hk : k < (p.R i).top) (r : ℤ) :
    (p.R (i+1)).q k r = 1 - (p.R i).q k r :=
  (p.next i).2 k (by have := p.growth i; unfold Pier.top at hk; unfold depth; omega) r

theorem flip (s : Split k a b) (hk : k < (p.R i).top)
    (ho : code (p.R i).q a < code (p.R i).q b) :
    code (p.R (i+1)).q b < code (p.R (i+1)).q a :=
  s.turn (p.tick hk) ho

theorem cycle (hk : k < (p.R i).top) : (p.R (i+2)).q k = (p.R i).q k := by
  funext r
  have hh : k < (p.R (i+1)).top := by
    have := p.growth i
    have := (p.R (i+1)).enough
    unfold Pier.top at *
    omega
  rw [p.tick hh,p.tick hk]
  omega

end Erdos195.Harbour.Run
