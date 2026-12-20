import Erdos195.FibreChain

/-! # Every surviving progression is an unpaid shallow split -/

namespace Erdos195.Fibre

open Ray

/-- Two consecutive batches, exactly two terms apiece. All four entries
are outside the prescribed central interval. -/
structure Trace (h : Bool) (g : Gauge) (e : Preference) (T : ℕ) (u : ℤ → ℕ)
    (a b : ℤ) (k : ℕ) : Prop where
  first : u a = u b
  next : u (2*b-a) = u b+1
  last : u (3*b-2*a) = u b+1
  large : T < a.natAbs ∧ T < b.natAbs ∧ T < (2*b-a).natAbs ∧ T < (3*b-2*a).natAbs
  fast : key e a k = false
  extra : h = false → key e a (k+1) = false
  escapes : 4*view h b + g k (view h b) < view h (2*b-a)

namespace Chain

variable {h : Bool} {g : Gauge} {e : Preference} {T : ℕ}
variable (p : Chain h g e T) {i k : ℕ} {a b : ℤ}

theorem shallow (s : Split k a b) (hb : p.stage b = i)
    (hab : p.pos a < p.pos b) (hbc : p.pos b < p.pos (2*b-a))
    (hcd : p.pos (2*b-a) < p.pos (3*b-2*a)) : k < (p.R i).K := by
  by_contra! hk
  have ha : p.stage a ≤ i := (p.deck.mono hab).trans hb.le
  have hp : code (turn e (p.R i).K) a < code (turn e (p.R i).K) b := by
    rcases lt_or_eq_of_le ha with ht | ht
    · exact turn_old s hk (p.R i).slow (p.old ht)
    · exact p.deck.sorted hab ht hb
  have hc : 2*b-a ∉ (p.R i).F := p.deck.missed hbc hb ((s.order_third _).mpr hp)
  exact lt_asymm ((turn_high s hk).mp hp) (p.paid s ha hb hc hcd).2.2

theorem priority (s : Split k a b) (hb : p.stage b = i)
    (hab : p.pos a < p.pos b) (hbc : p.pos b < p.pos (2*b-a))
    (hcd : p.pos (2*b-a) < p.pos (3*b-2*a))
    (hk : k < (p.R i).K) : code e a < code e b := by
  have ha : p.stage a ≤ i := (p.deck.mono hab).trans hb.le
  rcases lt_or_eq_of_le ha with ht | ht
  · rcases code_cases s.ne e with hp | hp
    · exact hp
    by_cases hc : 2*b-a ∈ (p.R i).F
    · have hlt : code e (3*b-2*a) < code e (2*b-a) :=
        (code_cases s.last.ne e).resolve_left (fun h => lt_asymm hp ((s.order_last e).mp h))
      have hc' : p.stage (2*b-a) = i :=
        le_antisymm (p.deck.first (i := i) hc) (hb.ge.trans (p.deck.mono hbc))
      have hn : 3*b-2*a ∉ (p.R i).F :=
        p.deck.missed hcd hc' ((turn_low s.last.symm hk).mpr hlt)
      exact False.elim (hn ((p.R i).env.last (p.old ht) hc
        (s.last.symm.index_lt (by omega) hlt)))
    · exact (p.paid s ha hb hc hcd).2.2
  · exact (turn_low s hk).mp (p.deck.sorted hab ht hb)

theorem trace (s : Split k a b) (hab : p.pos a < p.pos b)
    (hbc : p.pos b < p.pos (2*b-a)) (hcd : p.pos (2*b-a) < p.pos (3*b-2*a)) :
    Trace h g e T p.stage a b k := by
  let i := p.stage b
  have hb : p.stage b = i := rfl
  have ha : p.stage a ≤ i := p.deck.mono hab
  have hk := p.shallow s hb hab hbc hcd
  have hu := p.priority s hb hab hbc hcd hk
  have hp := (s.order_third e).mpr hu
  have hr : rank e (p.R i).K (2*b-a) < rank e (p.R i).K b :=
    s.third.index_lt (by omega) hp
  have hc : 2*b-a ∉ (p.R i).F := p.deck.missed hbc hb ((turn_low s.third hk).mpr hp)
  have he : p.stage a = i := (lt_or_eq_of_le ha).resolve_left fun ht =>
    hc ((p.R i).env.third (p.old ht) (p.on_row hb) hr)
  obtain ⟨hc',hd',_⟩ := p.paid s ha hb hc hcd
  have ht := (p.R i).env.overflow (p.on_row he) (p.on_row hb) hk hr hc
  have hi : 0 < i := Nat.pos_of_ne_zero (fun hi => by rw [hi,p.base] at hk; omega)
  have large (x : ℤ) (hx : i ≤ p.stage x) : T < x.natAbs := by
    by_contra! hle
    exact not_lt_of_ge (p.deck.first (i := 0) (p.initial _ hle)) (hi.trans_le hx)
  refine ⟨he,hc',hd',⟨large _ he.ge,large _ hb.ge,large _ (by rw [hc']; omega),
    large _ (by rw [hd']; omega)⟩,s.bit_fast hu,?_,by omega⟩
  rintro rfl
  exact (p.R i).env.double_fast s hk (p.on_row he) hc ht

end Chain
end Erdos195.Fibre
