import Erdos195.FibreRow
import Erdos195.Deck

/-! # The next signed batch settles all pending preferences -/

namespace Erdos195.Fibre

open Ray

structure Chain (h : Bool) (g : Gauge) (e : Preference) (T : ℕ) where
  R : ℕ → Row h g e
  base : (R 0).K = 0
  initial : ∀ x : ℤ, x.natAbs ≤ T → x ∈ (R 0).F
  growth : ∀ i, (R i).M < (R (i+1)).M
  bound : ∀ i, ∀ x ∈ (R i).F, x.natAbs ≤ (R (i+1)).M

variable {h : Bool} {g : Gauge} {e : Preference} {T : ℕ}

theorem chain_exists (h : Bool) (g : Gauge) (he : Fading e) (T : ℕ) :
    Nonempty (Chain h g e T) := by
  obtain ⟨r,hr,ht⟩ := Row.start h g he T
  choose step h₁ h₂ using fun s : Row h g e => s.more he
  let R : ℕ → Row h g e := Nat.rec r (fun _ s => step s)
  exact ⟨⟨R,hr,ht,fun i => h₁ (R i),fun i => h₂ (R i)⟩⟩

namespace Chain

variable (p : Chain h g e T) {i j k : ℕ} {a b : ℤ}

theorem inc : StrictMono fun j => (p.R j).M := strictMono_nat_of_lt_succ p.growth

def deck : Deck where
  S i := (p.R i).F
  q i := turn e (p.R i).K
  finite i := (p.R i).env.finite
  cover x := ⟨x.natAbs,(p.R x.natAbs).env.cover x (by
    have hu : x.natAbs ≤ (p.R x.natAbs).M := p.inc.id_le x.natAbs
    omega)⟩

noncomputable abbrev stage := p.deck.stage
noncomputable abbrev pos := p.deck.pos

theorem on_row (ha : p.stage a = i) : a ∈ (p.R i).F := by subst i; exact p.deck.here a

theorem old (ha : p.stage a < i) : a.natAbs ≤ (p.R i).M :=
  (p.bound _ a (p.deck.here a)).trans (p.inc.monotone (show p.stage a + 1 ≤ i from ha))

theorem counted (ha : p.stage a ≤ i) : a ∈ (p.R i).F := by
  rcases lt_or_eq_of_le ha with hh | hh
  · exact (p.R i).env.cover _ (by have := p.old hh; omega)
  · exact p.on_row hh

theorem zero : p.stage 0 = 0 :=
  Nat.eq_zero_of_le_zero (p.deck.first (i := 0) (p.initial _ (by simp)))

theorem first_zero {f : ℕ ≃ ℤ} (hf : p.deck.Orders f) : f 0 = 0 := by
  by_contra hn
  have hn' : 0 < f.symm 0 := Nat.pos_of_ne_zero (fun he => hn (by
    simpa using congrArg f he.symm))
  have ho : p.pos (f 0) < p.pos 0 := by simpa using hf _ _ (by
    rw [Equiv.symm_apply_apply]; exact hn')
  obtain ⟨k,s⟩ := split_exists (Ne.symm hn)
  have h₀ := p.zero
  have ha : p.stage (f 0) = 0 := Nat.eq_zero_of_le_zero ((p.deck.mono ho).trans h₀.le)
  exact lt_asymm (p.deck.sorted ho ha h₀) (turn_old s (by rw [p.base]; omega)
    (p.R 0).slow (by simp))

theorem next_bound (ha : p.stage a ≤ i) : a.natAbs ≤ (p.R (i+1)).M :=
  p.bound i a (p.counted ha)

theorem next_seen (ha : a.natAbs ≤ 5*(p.R (i+1)).M+3) : p.stage a ≤ i+1 :=
  p.deck.first ((p.R (i+1)).env.cover _ ha)

theorem paid (s : Split k a b) (ha : p.stage a ≤ i) (hb : p.stage b = i)
    (hc : 2*b-a ∉ (p.R i).F) (hcd : p.pos (2*b-a) < p.pos (3*b-2*a)) :
    p.stage (2*b-a) = i+1 ∧ p.stage (3*b-2*a) = i+1 ∧ code e a < code e b := by
  have hua := p.next_bound ha
  have hub := p.next_bound hb.le
  have hi : i < p.stage (2*b-a) := lt_of_not_ge (fun h => hc (p.counted h))
  have h₁ : p.stage (2*b-a) ≤ p.stage (3*b-2*a) := p.deck.mono hcd
  have h₂ : p.stage (3*b-2*a) ≤ i+1 := p.next_seen (by omega)
  have hc' : p.stage (2*b-a) = i+1 := by omega
  have hd' : p.stage (3*b-2*a) = i+1 := by omega
  have hk : k < (p.R (i+1)).K :=
    s.low (lt_of_le_of_lt (by omega) (p.R (i+1)).depth)
  exact ⟨hc',hd',(s.order_last e).mp ((turn_low s.last hk).mp (p.deck.sorted hcd hc' hd'))⟩

end Chain
end Erdos195.Fibre
