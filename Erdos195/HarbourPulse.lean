import Erdos195.HarbourGeometry

/-! # The obstruction from a slow old first point is a marker passage -/

namespace Erdos195.Harbour.Run

open Sieve Ray Island

variable {u g : ℕ → ℕ} {T : ℕ} (p : Run u g T)
  {i j k : ℕ} {a b c d x y : ℤ}

omit p in
theorem passage {e : Preference} (s : Split k a b) (ho : code e b < code e a) :
    Pass e a k (3*b-2*a) := by
  obtain ⟨r,m,n,hr,hr',hp,rfl,rfl⟩ := s
  rw [show 3*((2:ℤ)^k*n+r)-2*(2^k*m+r) = 2^k*(3*n-2*m)+r by ring]
  have h : (3*n-2*m)%2 ≠ m%2 := by omega
  rw [code_split _ _ _ hp.symm] at ho
  exact ⟨⟨r,_,_,hr,hr',h,rfl,rfl⟩,(code_split _ _ _ h).mpr (by omega)⟩

theorem late (s : Split k a b) (hb : p.stage b = i)
    (hbc : p.pos b < p.pos (2*b-a)) (hcd : p.pos (2*b-a) < p.pos (3*b-2*a))
    (ha : p.stage a < i) (ho : code (p.R i).q b < code (p.R i).q a) : False := by
  obtain ⟨fc,fd⟩ := p.old_sides ha hb hbc hcd
  have hc : i ≤ p.stage (2*b-a) := hb.ge.trans (p.deck.mono hbc)
  have hd : p.stage (2*b-a) ≤ p.stage (3*b-2*a) := p.deck.mono hcd
  have hu : code (p.R i).q (3*b-2*a) < code (p.R i).q (2*b-a) :=
    (code_cases s.last.ne _).resolve_left (fun h => lt_asymm ho ((s.order_last _).mp h))
  rcases lt_or_eq_of_le hc with ht | ht
  · obtain ⟨hn,hn'⟩ := p.nearby ha.le hb
    have hc' := p.same ht hn fc
    have hd' := p.same (ht.trans_le hd) hn' fd
    have hv : code (p.R (i+2)).q (2*b-a) < code (p.R (i+2)).q (3*b-2*a) :=
      p.deck.sorted hcd hc' hd'
    exact lt_asymm hu ((s.last.congr (p.cycle (p.shallow s ha.le hb))).mp hv)
  · have hs : (3*b-2*a).natAbs ≤ 2*(2*b-a).natAbs+(p.R i).M := by
      have := p.old ha
      omega
    exact p.deck.missed hcd ht.symm hu ⟨fd,(p.R i).down _ (p.on_row ht.symm).2 _
      ⟨k,s.last.symm,hu,hs,.inr (.inl ⟨a,p.old ha,passage s ho⟩)⟩⟩

theorem fast (s : Split k a b) (hb : p.stage b = i) (hab : p.pos a < p.pos b)
    (hbc : p.pos b < p.pos (2*b-a)) (hcd : p.pos (2*b-a) < p.pos (3*b-2*a)) :
    code (p.R i).q a < code (p.R i).q b := by
  have ha := (p.deck.mono hab).trans hb.le
  rcases lt_or_eq_of_le ha with ht | ht
  · exact (code_cases s.ne _).resolve_right (p.late s hb hbc hcd ht)
  · exact p.deck.sorted hab ht hb

theorem align (s : Split k a b) (hb : p.stage b = i) (ha : p.stage a ≤ i)
    (hbc : p.pos b < p.pos (2*b-a)) (hcd : p.pos (2*b-a) < p.pos (3*b-2*a))
    (ho : code (p.R i).q a < code (p.R i).q b) :
    Face i (2*b-a) ∧ (2*b-a) ∉ (p.R i).F ∧
      p.stage (2*b-a) = i+2 ∧ p.stage (3*b-2*a) = i+2 := by
  have hc : i ≤ p.stage (2*b-a) := hb.ge.trans (p.deck.mono hbc)
  have hd : p.stage (2*b-a) ≤ p.stage (3*b-2*a) := p.deck.mono hcd
  obtain ⟨hn,hn'⟩ := p.nearby ha hb
  have fc : Face i (2*b-a) := by
    by_contra hf
    have hc' := p.other hc hn hf
    have hd' := p.other (hc.trans hd) hn' (opp_last (p.side hb) hf)
    exact lt_asymm (p.deck.sorted hcd hc' hd')
      (p.flip s.last (p.shallow s ha hb) ((s.order_last _).mpr ho))
  have miss := p.deck.missed hbc hb ((s.order_third _).mpr ho)
  have ht := (lt_or_eq_of_le hc).resolve_right (fun he => miss (p.on_row he.symm))
  have hc' := p.same ht hn fc
  have fd : Face i (3*b-2*a) := by
    by_contra hf
    have hd' := p.other (hc.trans hd) hn' hf
    omega
  exact ⟨fc,fun h => miss ⟨fc,h⟩,hc',p.same (ht.trans_le hd) hn' fd⟩

end Erdos195.Harbour.Run
