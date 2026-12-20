import Erdos195.SieveClock

/-! # Geometry of alternating ray stages -/

namespace Erdos195.Sieve

open Ray

variable {i j k : ℕ} {a b c d x : ℤ}

theorem face_step (hf : Face i x) (hn : x ≠ 0) : ¬Face (i+1) x := by
  unfold Face at *
  split_ifs at * <;> omega

theorem opp_step (hf : ¬Face i x) : Face (i+1) x := by
  unfold Face at *
  split_ifs at * <;> omega

theorem opp_last (hb : Face i b) (hc : ¬ Face i (2*b-a)) : ¬Face i (3*b-2*a) := by
  unfold Face at *
  split_ifs at * <;> omega

theorem opp_first (hb : Face i b) (hc : ¬Face i (2*b-a)) :
    Face i a ∧ a ≠ 0 ∧ (2*b-a).natAbs ≤ 2*a.natAbs := by
  unfold Face at *
  split_ifs at * <;> omega

theorem opp_outer (hb : Face i b) (hd : ¬Face i (3*b-2*a)) :
    Face i a ∧ a ≠ 0 ∧ (3*b-2*a).natAbs ≤ 2*a.natAbs := by
  unfold Face at *
  split_ifs at * <;> omega

namespace Road

variable (p : Road)

theorem side (hx : p.stage x = i) : Face i x := (p.on_row hx).1

theorem cap (hx : p.stage x = i) : x.natAbs ≤ (p.R i).cap := (p.R i).bound (p.on_row hx)

theorem old (hx : p.stage x < i) : x.natAbs ≤ (p.R i).M := by
  have hh : (p.R (p.stage x+1)).M ≤ (p.R i).M :=
    p.inc.monotone (show p.stage x+1 ≤ i from hx)
  have := p.growth (p.stage x)
  have := p.cap (x := x) rfl
  omega

theorem small (hx : p.stage x ≤ i) : x.natAbs ≤ (p.R i).cap := by
  rcases lt_or_eq_of_le hx with h | h
  · have := p.old h
    exact this.trans (p.R i).enough
  · exact p.cap h

theorem shallow (s : Split k a b) (ha : p.stage a ≤ i) (hb : p.stage b = i) :
    k < (p.R i).K :=
  s.low (lt_of_le_of_lt (b := 2*(p.R i).cap) (by have := p.small ha; have := p.cap hb; omega) (p.R i).room)

theorem prior (ha : p.stage a < i) (hfa : Face i a) (hn : a ≠ 0)
    (hx : ¬Face i x) (hs : x.natAbs ≤ 2*a.natAbs) : p.stage x < i := by
  let j := p.stage a
  have hfj : Face j a := p.side rfl
  have hj : j+1 < i := by
    change j < i at ha
    exact (lt_or_eq_of_le (Nat.succ_le_of_lt ha)).resolve_right
      (fun he => face_step hfj hn (by rw [show j+1 = i from he]; exact hfa))
  have hfx : Face (j+1) x := by
    unfold Face at *
    split_ifs at * <;> omega
  have hu := p.growth j
  have hma : a.natAbs ≤ (p.R j).cap := p.cap rfl
  exact lt_of_le_of_lt (p.deck.first (i := j+1) ((p.R (j+1)).cover hfx (by omega))) hj

theorem old_sides (ha : p.stage a < i) (hb : p.stage b = i)
    (hbc : p.pos b < p.pos (2*b-a)) (hcd : p.pos (2*b-a) < p.pos (3*b-2*a)) :
    Face i (2*b-a) ∧ Face i (3*b-2*a) := by
  have hc : i ≤ p.stage (2*b-a) := hb.ge.trans (p.deck.mono hbc)
  have hd : i ≤ p.stage (3*b-2*a) := hc.trans (p.deck.mono hcd)
  constructor
  · by_contra hn
    obtain ⟨hf,hn',hs⟩ := opp_first (p.side hb) hn
    exact (not_lt.mpr hc) (p.prior ha hf hn' hn hs)
  · by_contra hn
    obtain ⟨hf,hn',hs⟩ := opp_outer (p.side hb) hn
    exact (not_lt.mpr hd) (p.prior ha hf hn' hn hs)

def Near (i : ℕ) (x : ℤ) := x.natAbs ≤ 5*(p.R i).cap

theorem nearby (ha : p.stage a ≤ i) (hb : p.stage b = i) :
    p.Near i (2*b-a) ∧ p.Near i (3*b-2*a) := by
  have := p.small ha
  have := p.cap hb
  unfold Near
  omega

theorem other (hx : i ≤ p.stage x) (hn : p.Near i x) (hf : ¬Face i x) :
    p.stage x = i+1 := by
  have hl := (lt_or_eq_of_le hx).resolve_right (fun he => hf (p.side he.symm))
  have := p.growth i
  unfold Near at hn
  exact le_antisymm (p.deck.first (i := i+1)
    ((p.R (i+1)).cover (opp_step hf) (by omega))) hl

theorem same (hx : i < p.stage x) (hn : p.Near i x) (hf : Face i x) :
    p.stage x = i+2 := by
  have hne : x ≠ 0 := by rintro rfl; rw [p.axis] at hx; omega
  have hl := (lt_or_eq_of_le (show i+1 ≤ p.stage x from hx)).resolve_right
    (fun he => face_step hf hne (p.side he.symm))
  have := p.growth i
  have hh : (p.R (i+1)).M < (p.R (i+2)).M := p.inc (by omega)
  unfold Near at hn
  exact le_antisymm (p.deck.first (i := i+2)
    ((p.R (i+2)).cover ((face_two _ _).mpr hf) (by omega))) hl

end Road
end Erdos195.Sieve
