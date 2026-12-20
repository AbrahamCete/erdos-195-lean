import Erdos195.SieveHigh

/-! # Confinement at a provisional level -/

namespace Erdos195.Sieve.Road

open Ray Island

variable (p : Road) {i k : ℕ} {a b : ℤ}

theorem crosses (hp : p.Promotes) (s : Split k a b) (hb : p.stage b = i)
    (hab : p.pos a < p.pos b) (hbc : p.pos b < p.pos (2*b-a))
    (hcd : p.pos (2*b-a) < p.pos (3*b-2*a)) :
    ¬Face i (2*b-a) ∧ (p.R i).L ≤ k ∧ k < (p.R i).K ∧ p.stage a = i := by
  have ha : p.stage a ≤ i := (p.deck.mono hab).trans hb.le
  have hn := p.inactive s hb hab hbc hcd
  have hk := p.shallow s ha hb
  have hl := le_of_not_gt (fun h => hn (hp _ _ h))
  have ho := p.selected s hl hb hab
  have hmiss := p.deck.missed hbc hb ((s.order_third _).mpr ho)
  have hc : i < p.stage (2*b-a) := (lt_or_eq_of_le (hb.ge.trans
    (p.deck.mono hbc))).resolve_right (fun he => hmiss (p.on_row he.symm))
  have hd : p.stage (2*b-a) ≤ p.stage (3*b-2*a) := p.deck.mono hcd
  obtain ⟨hc₁,hd₁⟩ := p.nearby ha hb
  have hf : ¬Face i (2*b-a) := by
    intro ht
    have hc' := p.same hc hc₁ ht
    by_cases h : Face i (3*b-2*a)
    · have hd' := p.same (hc.trans_le hd) hd₁ h
      exact lt_asymm (p.deck.sorted hcd hc' hd')
        (p.promote_flip s.last hk hp hn ((s.order_last _).mpr ho))
    · have hd' := p.other (hc.le.trans hd) hd₁ h
      omega
  exact ⟨hf,hl,hk,(lt_or_eq_of_le ha).resolve_left (fun ht =>
    hf (p.old_sides ht hb hbc hcd).1)⟩

theorem beyond (hp : p.Promotes) (s : Split k a b) (hb : p.stage b = i)
    (hab : p.pos a < p.pos b) (hbc : p.pos b < p.pos (2*b-a))
    (hcd : p.pos (2*b-a) < p.pos (3*b-2*a)) :
    (p.R i).L < b.natAbs ∧ (p.R i).L < (2*b-a).natAbs ∧ 2^k < (b-a).natAbs := by
  obtain ⟨hf,hl,_,_⟩ := p.crosses hp s hb hab hbc hcd
  have ho := p.selected s hl hb hab
  have hs := p.near_slow hl hb (bit_slow s ho)
  have hu := p.far_fast hl (hb.ge.trans (p.deck.mono hbc)) hf
    (s.third.bit_fast ((s.order_third _).mpr ho))
  have ht := (p.R i).tall hl
  have hb' := p.side hb
  have hh : (2:ℤ)^k < ((b-a).natAbs:ℤ) := by
    unfold Face at *
    split_ifs at * <;> omega
  exact ⟨by omega,by omega,by exact_mod_cast hh⟩

theorem odd_part (s : Split k a b) (hh : 2^k < (b-a).natAbs) :
    ∃ q : ℕ, 3 ≤ q ∧ q%2 = 1 ∧ (b-a).natAbs = 2^k*q := by
  obtain ⟨q,hq,he⟩ := Split.signed_iff.mp s
  have hq' : q.natAbs % 2 = 1 := by omega
  have hw : (b-a).natAbs = 2^k*q.natAbs := by
    rw [he,Int.natAbs_mul,Int.natAbs_pow]
    rfl
  have hq'' : q.natAbs ≠ 1 := by
    intro h
    rw [hw,h,mul_one] at hh
    omega
  exact ⟨q.natAbs,by omega,hq',hw⟩

theorem locate (hp : p.Promotes) {f : ℕ ≃ ℤ} (hf : p.deck.Orders f) (h : Four f a b) :
    ∃ i, Bounds (p.R i).L (p.R i).top a b ∧
      ((i%2 = 0 ∧ 0 < b ∧ 2*b-a < 0) ∨ (i%2 = 1 ∧ b < 0 ∧ 0 < 2*b-a)) := by
  obtain ⟨k,s⟩ := split_exists (show a ≠ b from fun he => (ne_of_lt h.1) (congrArg f.symm he))
  let i := p.stage b
  have hb : p.stage b = i := rfl
  have hab := hf _ _ h.1
  have hbc := hf _ _ h.2.1
  have hcd := hf _ _ h.2.2
  obtain ⟨hc,hl,hk,ha⟩ := p.crosses hp s hb hab hbc hcd
  obtain ⟨ht,hu,hh⟩ := p.beyond hp s hb hab hbc hcd
  obtain ⟨q,hq,ho,he⟩ := odd_part s hh
  have hfa := p.cap ha
  have hfb := p.cap hb
  have hs := p.side hb
  refine ⟨i,⟨?_,?_,?_,?_,k,q,hl,by unfold Row.top; omega,hq,ho,he⟩,?_⟩ <;>
    (try simp only [Inside,Row.top]) <;> unfold Face at * <;> split_ifs at * <;> omega

end Erdos195.Sieve.Road
