import Erdos195.SieveGeometry
import Erdos195.Spectrum

/-! # Avoiding every step at active levels, with no bound on its odd part -/

namespace Erdos195.Sieve.Road

open Ray Island

variable (p : Road) {i k : ℕ} {a b : ℤ}

theorem early (s : Split k a b) (hb : p.stage b = i)
    (hbc : p.pos b < p.pos (2*b-a)) (hcd : p.pos (2*b-a) < p.pos (3*b-2*a))
    (ha : p.stage a ≤ i) (hk : k ∈ (p.R i).A) (ho : code (p.q i) a < code (p.q i) b) :
    False := by
  have hc : i ≤ p.stage (2*b-a) := hb.ge.trans (p.deck.mono hbc)
  have hd : i ≤ p.stage (3*b-2*a) := hc.trans (p.deck.mono hcd)
  by_cases hf : Face i (2*b-a)
  · have hs : (2*b-a).natAbs ≤ 2*b.natAbs+(p.R i).M := by
      rcases lt_or_eq_of_le ha with ht | ht
      · have := p.old ht
        omega
      · have hfa := p.side ht
        have hfb := p.side hb
        unfold Face at *
        split_ifs at * <;> omega
    have hu := (s.order_third _).mpr ho
    exact p.deck.missed hbc hb hu ((p.R i).down (p.on_row hb) hf hs s.third hk hu)
  · obtain ⟨hn,hn'⟩ := p.nearby ha hb
    have hc' := p.other hc hn hf
    have hd' := p.other hd hn' (opp_last (p.side hb) hf)
    exact lt_asymm (p.deck.sorted hcd hc' hd')
      (p.flip s.last (p.shallow s ha hb) hk ((s.order_last _).mpr ho))

theorem late (s : Split k a b) (hb : p.stage b = i)
    (hbc : p.pos b < p.pos (2*b-a)) (hcd : p.pos (2*b-a) < p.pos (3*b-2*a))
    (ha : p.stage a < i) (hk : k ∈ (p.R i).A) (ho : code (p.q i) b < code (p.q i) a) :
    False := by
  obtain ⟨fc,fd⟩ := p.old_sides ha hb hbc hcd
  have hc : i ≤ p.stage (2*b-a) := hb.ge.trans (p.deck.mono hbc)
  have hd : p.stage (2*b-a) ≤ p.stage (3*b-2*a) := p.deck.mono hcd
  have hu : code (p.q i) (3*b-2*a) < code (p.q i) (2*b-a) :=
    (code_cases s.last.ne _).resolve_left (fun h => lt_asymm ho ((s.order_last _).mp h))
  rcases lt_or_eq_of_le hc with ht | ht
  · obtain ⟨hn,hn'⟩ := p.nearby ha.le hb
    have hc' := p.same ht hn fc
    have hd' := p.same (ht.trans_le hd) hn' fd
    have hv : code (p.q (i+2)) (2*b-a) < code (p.q (i+2)) (3*b-2*a) :=
      p.deck.sorted hcd hc' hd'
    exact lt_asymm hu ((s.last.congr (p.cycle (p.shallow s ha.le hb) hk)).mp hv)
  · have hs : (3*b-2*a).natAbs ≤ 2*(2*b-a).natAbs+(p.R i).M := by
      have := p.old ha
      omega
    exact p.deck.missed hcd ht.symm hu
      ((p.R i).down (p.on_row ht.symm) fd hs s.last.symm hk hu)

theorem inactive (s : Split k a b) (hb : p.stage b = i)
    (hab : p.pos a < p.pos b) (hbc : p.pos b < p.pos (2*b-a))
    (hcd : p.pos (2*b-a) < p.pos (3*b-2*a)) : k ∉ (p.R i).A := by
  intro hk
  have ha : p.stage a ≤ i := (p.deck.mono hab).trans hb.le
  rcases code_cases s.ne (p.q i) with h | h
  · exact p.early s hb hbc hcd ha hk h
  · have ht := (lt_or_eq_of_le ha).resolve_right (fun he =>
      lt_asymm h (p.deck.sorted hab he hb))
    exact p.late s hb hbc hcd ht hk h

theorem avoids {D : Set ℕ} (H : p.Guards D) {f : ℕ ≃ ℤ} (hf : p.deck.Orders f)
    (hp : Four f a b) (s : Split k a b) : k ∉ D := by
  intro hk
  have h₁ := hf _ _ hp.1
  have h₂ := hf _ _ hp.2.1
  have h₃ := hf _ _ hp.2.2
  exact p.inactive s rfl h₁ h₂ h₃ (H _ _ (p.shallow s (p.deck.mono h₁) rfl) hk)

end Erdos195.Sieve.Road

namespace Erdos195

open Sieve Island Ray

/-- The mask can be infinite. Every odd part is excluded on every
selected level in the same enumeration. -/
theorem prescribed_levels (D : Set ℕ) (H : Diverges D) :
    ∃ f : ℕ ≃ ℤ, f 0 = 0 ∧ ∀ a b, Four f a b → ∀ k ∈ D, ¬Split k a b := by
  obtain ⟨p,hp,_,_⟩ := H.road 0 (fun _ => 0)
  obtain ⟨f,hf⟩ := p.deck.enumerate
  exact ⟨f,p.first_zero hf,fun _ _ h _ hk s => p.avoids hp hf h s hk⟩

end Erdos195
