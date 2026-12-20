import Erdos195.CornerOrder

/-! # Exact four-term check of the construction -/

namespace Erdos195.Corner.Build

open Ray

variable {a b c d t s : ℤ}

private theorem internal (ht : 8 ≤ t) (hs : s ≤ 8)
    (ha : -t-s ≤ a) (ha' : a < 2*t+s) (hc : -t-s ≤ c) (hc' : c < 2*t+s)
    (e : c = 2*b-a) (h : order t a b) (k : order t b c)
    (he : block t a = block t c) : False := by
  have := cases_block a t
  have := cases_block c t
  have := mono h
  have := mono k
  exact row_clean h k (by omega) (by omega) e (by omega)

theorem clean (ht : 8 ≤ t) (hs : s ≤ 8) :
    Clean (order t) 0 t ∧ Clean (order t) (-t-s) 0 ∧ Clean (order t) t (2*t+s) := by
  constructor
  · intro a b c ha ha' hc hc' e h k
    exact internal ht (show (0:ℤ) ≤ 8 by decide) (by omega) (by omega) (by omega)
      (by omega) e h k (by unfold block; split_ifs <;> omega)
  constructor
  · intro a b c ha ha' hc hc' e h k
    exact internal ht hs ha (by omega) hc (by omega) e h k
      (by unfold block; split_ifs; omega)
  · intro a b c ha ha' hc hc' e h k
    exact internal ht hs (by omega) ha' (by omega) hc' e h k
      (by unfold block; split_ifs <;> omega)

private theorem launch (ha : block t a = 0) (hb : block t b = 0)
    (hc : block t c ≠ 0) (hd : block t c = block t d)
    (e : c = 2*b-a) (f : d = 2*c-b) (h : order t a b) (k : order t c d) : False := by
  have := cases_block a t
  have := cases_block b t
  have hi := middle h ha hb
  have hj := short (side k hd hc) (by omega)
  obtain ⟨i,hs⟩ := split_exists (show a ≠ b from fun he => hi.ne (congrArg _ he.symm))
  rw [show d = 3*b-2*a by omega,e] at hj
  exact lt_asymm hi ((hs.order_last _).mp hj)

private theorem across (ht : 8 ≤ t) (hs : s = 8-2*(t%2))
    (ha : -t-s ≤ a) (hd : d < 2*t+s) (ha' : block t a = 1) (hb : block t b = 1)
    (hc : block t c = 2) (hd' : block t d = 2)
    (e : c = 2*b-a) (f : d = 2*c-b) (h : order t a b) (k : order t c d) : False := by
  have := cases_block b t
  have := cases_block c t
  have p := normal (side h (ha'.trans hb.symm) (by omega)) (by omega) (by omega)
  have q := normal (side k (hc.trans hd'.symm) (by omega)) (by omega) (by omega)
  have ch := covered t (-b) (c-t) (by omega) (by omega) (by omega) (by omega)
  rw [show -t-2*(-b)-(c-t) = a by omega,neg_neg,show t+(c-t) = c by omega,
    show 2*t+2*(c-t)+-b = d by omega] at ch
  rcases ch with r|r|r|r
  · exact r p.1
  · exact r q.1
  · exact p.2 r
  · exact q.2 r

theorem safe (ht : 8 ≤ t) (hs : s = 8-2*(t%2)) : Safe (order t) (-t-s) (2*t+s) := by
  intro a b c d ha ha' hd hd' e f h i k
  have := mono h
  have := mono i
  have := mono k
  by_cases he : block t a = block t c
  · exact internal ht (by omega : s ≤ 8) ha ha' (by omega) (by omega) e h i he
  by_cases hf : block t b = block t d
  · exact internal ht (by omega : s ≤ 8) (by omega) (by omega) hd hd' f i k hf
  have := cases_block a t
  have := cases_block b t
  have := cases_block c t
  have := cases_block d t
  by_cases h₀ : block t a = 0
  · exact launch h₀ (by omega) (by omega) (by omega) e f h k
  · exact across ht hs ha hd' (by omega) (by omega) (by omega) (by omega) e f h k

theorem stage (ht : 8 ≤ t) (hs : s = 8-2*(t%2)) : Stage (order t) t s s := by
  refine ⟨line t,?_,?_,safe ht hs⟩
  · intro a b ha ha' _ hb
    exact .inl (by unfold block; split_ifs <;> omega)
  · intro a b _ ha hb _
    exact .inl (by unfold block; split_ifs <;> omega)

end Erdos195.Corner.Build
