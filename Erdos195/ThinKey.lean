import Erdos195.Stages
import Erdos195.Tiers

/-! # The locally finite order and its one-stage comparisons -/

namespace Erdos195.Thin

open Island Ray

variable {e : Preference} {x y : ℤ} {s k : ℕ}

def Spin (e : Preference) (s : ℕ) (x y : ℤ) :=
  (s=0 ∧ code e x < code e y) ∨ (s=1 ∧ code e y < code e x)

theorem spin_exists (e : Preference) (h : x ≠ y) : ∃ s, Spin e s x y := by
  rcases code_cases h e with h | h
  · exact ⟨0,.inl ⟨rfl,h⟩⟩
  · exact ⟨1,.inr ⟨rfl,h⟩⟩

theorem Spin.le (h : Spin e s x y) : s ≤ 1 := by unfold Spin at h; omega

theorem Spin.middle (h : Spin e s x y) (t : Split k x y) :
    Spin e (1-s) y (2*y-x) := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact .inr ⟨rfl,(t.order_third e).mpr h⟩
  · exact .inl ⟨rfl,(code_cases t.third.symm.ne e).resolve_right (fun g =>
      lt_asymm h ((t.order_third e).mp g))⟩

theorem Spin.last (h : Spin e s x y) (t : Split k x y) :
    Spin e s (2*y-x) (3*y-2*x) := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact .inl ⟨rfl,(t.order_last e).mpr h⟩
  · exact .inr ⟨rfl,(code_cases t.last.symm.ne e).resolve_right (fun g =>
      lt_asymm h ((t.order_last e).mp g))⟩

def paint (e : Preference) (t : ℕ) : Preference :=
  if t%2 = 0 then e else fun k r => 1-e k r

theorem Spin.paint_lt (h : Spin e s x y) (t : ℕ) :
    code (paint e t) x < code (paint e t) y ↔ t%2 = s := by
  have hn : x ≠ y := by
    rintro rfl
    rcases h with ⟨_,h⟩ | ⟨_,h⟩ <;> exact lt_irrefl _ h
  obtain ⟨k,g⟩ := split_exists hn
  unfold paint
  split
  · rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact iff_of_true h (by omega)
    · exact iff_of_false h.not_gt (by omega)
  · rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact iff_of_false (lt_asymm (g.turn (fun _ => rfl) h)) (by omega)
    · exact iff_of_true (g.symm.turn (fun _ => rfl) h) (by omega)

namespace Plan

variable (p : Plan) {i : ℕ} {a b : ℤ}

noncomputable def colour (i : ℕ) (x : ℤ) := tier (p.V i x) x

noncomputable def row (i : ℕ) (x : ℤ) : Lex (ℤ × Lex (ℕ × Lex (ℕ → Bool))) :=
  toLex (-(p.H i x:ℤ),toLex (p.colour i x, code (paint (p.e i) (p.colour i x)) x))

noncomputable def orderKey (x : ℤ) : Lex (ℕ × Lex (ℤ × Lex (ℕ × Lex (ℕ → Bool)))) :=
  toLex (p.stage x,p.row (p.stage x) (orient (p.stage x) x))

theorem row_inj (i : ℕ) : Function.Injective (p.row i) := by
  intro x y he
  unfold row at he
  obtain ⟨_,h⟩ := Prod.mk.inj (toLex.injective he)
  obtain ⟨ht,hc⟩ := Prod.mk.inj (toLex.injective h)
  rw [ht] at hc
  exact code_injective _ hc

theorem key_inj : Function.Injective p.orderKey := by
  intro x y he
  unfold orderKey at he
  obtain ⟨hs,hr⟩ := Prod.mk.inj (toLex.injective he)
  rw [hs] at hr
  simpa using congrArg (orient (p.stage y)) (p.row_inj _ hr)

theorem mono (h : p.orderKey x < p.orderKey y) : p.stage x ≤ p.stage y := by
  unfold orderKey at h
  rcases Prod.Lex.lt_iff.mp h with h | h
  · exact h.le
  · exact h.1.le

theorem finite_lower (x : ℤ) : {y | p.orderKey y < p.orderKey x}.Finite := by
  let R := p.K (p.stage x+1)
  apply (Set.finite_Icc (-(R:ℤ)) R).subset
  intro y hy
  have := p.small_next (x := y) rfl
  have := p.inc.monotone (Nat.add_le_add_right (p.mono hy) 1)
  apply Set.mem_Icc.mpr
  unfold R
  omega

def Before (i : ℕ) (x y : ℤ) := p.orderKey (orient i x) < p.orderKey (orient i y)

theorem before_ne (h : p.Before i x y) : x ≠ y := by
  rintro rfl
  exact lt_irrefl _ h

theorem visits (h : p.Before i x y) : p.visit i x ≤ p.visit i y := p.mono h

theorem before_iff (hx : p.visit i x = i) (hy : p.visit i y = i) :
    p.Before i x y ↔ p.row i x < p.row i y := by
  unfold Before orderKey
  unfold visit at hx hy
  rw [hx,hy,orient_twice,orient_twice,Prod.Lex.lt_iff]
  simp

theorem descends (h : p.Before i x y) (hx : p.visit i x = i) (hy : p.visit i y = i) :
    p.H i y ≤ p.H i x := by
  have hh := (p.before_iff hx hy).mp h
  unfold row at hh
  simp only [Prod.Lex.lt_iff,ofLex_toLex] at hh
  omega

theorem cell_order (hx : p.visit i x = i) (hy : p.visit i y = i)
    (ht : p.H i x = p.H i y) (hs : Spin (p.e i) s x y) :
    p.Before i x y ↔ Edge (p.V i x) s x y := by
  have hv : p.V i y = p.V i x := congrArg scale ht.symm
  rw [p.before_iff hx hy]
  unfold row colour Edge
  simp only [Prod.Lex.lt_iff,ofLex_toLex,hv,ht,lt_self_iff_false,true_and,false_or,eq_self]
  by_cases h : tier (p.V i x) x = tier (p.V i x) y
  · simp only [← h,hs.paint_lt]
  · simp only [h,false_and]

theorem local_low (h : p.Before i x y) (hx : p.visit i x = i) (hy : p.visit i y = i)
    (t : Split k x y) (hk : k < p.K i) : code (p.e i) x < code (p.e i) y := by
  rcases code_cases t.ne (p.e i) with h' | h'
  · exact h'
  · exact False.elim ((p.low t.symm hk h').not_ge (p.descends h hx hy))

end Plan

end Erdos195.Thin
