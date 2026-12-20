import Erdos195.FoldTest
import Erdos195.Clock

/-!
# Foldable words with arbitrary prescribed coverage

List multiples of three through radius 3N in reverse code order, then
the other residues through radius N in ordinary code order. Folds, unlike
two opposite binary rails, allow this family for every N.
-/

namespace Erdos195.Fold.Shield

open Ray

def primary (N : ℕ) (x : ℤ) := x%3 = 0 ∧ x.natAbs ≤ 3*N
def secondary (N : ℕ) (x : ℤ) := x%3 ≠ 0 ∧ x.natAbs ≤ N

def back (N : ℕ) : Set ℤ := {x | x%3 ≠ 0 ∧ x.natAbs ≤ 5*N}
def budget (N : ℕ) := 2^(6*N+1)
def cut (N : ℕ) := 2*budget N+2

noncomputable def pos (N : ℕ) (e : Preference) (x : ℤ) : ℕ := by
  classical
  exact if primary N x then budget N - index e (6*N+1) x
    else if secondary N x then budget N + 1 + index e (6*N+1) x
    else cut N + if 0 ≤ x then 2*x.natAbs else 2*x.natAbs+1

variable {N : ℕ} {e : Preference} {x y a b : ℤ}

theorem old : pos N e x < cut N ↔ primary N x ∨ secondary N x := by
  have hb : index e (6*N+1) x ≤ budget N := Thin.index_le _ _ _
  unfold pos cut
  split_ifs <;> simp_all <;> omega

theorem precedes (hx : x.natAbs ≤ 3*N) (hy : y.natAbs ≤ 3*N)
    (hlt : code e x < code e y) : index e (6*N+1) x < index e (6*N+1) y := by
  obtain ⟨k,s⟩ := split_exists (show x ≠ y from fun he =>
    hlt.ne (congrArg (code e) he))
  have := Nat.lt_two_pow_self (n := 6*N+1)
  exact s.index_lt (s.low (by omega)) hlt

theorem first (hx : primary N x) (hy : secondary N y) : pos N e x < pos N e y := by
  have h : ¬ primary N y := fun h => hy.1 h.1
  unfold pos
  rw [ite_eq_left hx,ite_eq_right h,ite_eq_left hy]
  omega

theorem same_first (hx : primary N x) (hy : primary N y) (hlt : code e y < code e x) :
    pos N e x < pos N e y := by
  have h := precedes hy.2 hx.2 hlt
  have hb : index e (6*N+1) x ≤ budget N := Thin.index_le _ _ _
  unfold pos
  rw [ite_eq_left hx,ite_eq_left hy]
  omega

theorem same_second (hx : secondary N x) (hy : secondary N y) (hlt : code e x < code e y) :
    pos N e x < pos N e y := by
  have h₁ : ¬ primary N x := fun h => hx.1 h.1
  have h₂ : ¬ primary N y := fun h => hy.1 h.1
  have h := precedes (N := N) (hx.2.trans (by omega)) (hy.2.trans (by omega)) hlt
  unfold pos
  rw [ite_eq_right h₁,ite_eq_right h₂,ite_eq_left hx,ite_eq_left hy]
  omega

theorem inj (N : ℕ) (e : Preference) : Function.Injective (pos N e) := by
  intro x y he
  by_contra hn
  by_cases hx : pos N e x < cut N
  · have hy := old.mp (show pos N e y < cut N by omega)
    rcases old.mp hx with hx | hx <;> rcases hy with hy | hy
    · rcases code_cases hn e with h | h
      · exact he.symm.not_lt (same_first hy hx h)
      · exact he.not_lt (same_first hx hy h)
    · exact he.not_lt (first hx hy)
    · exact he.symm.not_lt (first hy hx)
    · rcases code_cases hn e with h | h
      · exact he.not_lt (same_second hx hy h)
      · exact he.symm.not_lt (same_second hy hx h)
  · have hy := mt old.mpr (show ¬pos N e y < cut N by omega)
    have hx' := mt old.mpr hx
    unfold pos at he
    rw [ite_eq_right (not_or.mp hx').1,ite_eq_right (not_or.mp hy).1,ite_eq_right (not_or.mp hx').2,
      ite_eq_right (not_or.mp hy).2] at he
    split_ifs at he <;> omega

theorem pair (h : pos N e a < pos N e b) (hb : pos N e b < cut N) :
    (primary N a ∧ primary N b ∧ code e b < code e a) ∨
    (primary N a ∧ secondary N b) ∨
    (secondary N a ∧ secondary N b ∧ code e a < code e b) := by
  have hn : a ≠ b := fun he => h.ne (congrArg _ he)
  rcases old.mp (h.trans hb) with ha | ha <;> rcases old.mp hb with hb | hb
  · exact Or.inl ⟨ha,hb,(code_cases hn.symm e).resolve_right (fun g =>
      lt_asymm h (same_first hb ha g))⟩
  · exact Or.inr (Or.inl ⟨ha,hb⟩)
  · exact (lt_asymm h (first hb ha)).elim
  · exact Or.inr (Or.inr ⟨ha,hb,(code_cases hn e).resolve_right (fun g =>
      lt_asymm h (same_second hb ha g))⟩)

theorem closed (N : ℕ) (e : Preference) : Closed (pos N e) (cut N) := by
  intro a b hab hbc hc
  have h := pair hab (hbc.trans hc)
  have g := pair hbc hc
  obtain ⟨k,s⟩ := split_exists (show a ≠ b from fun he => hab.ne (congrArg _ he))
  rcases h with ⟨ha,hb,h⟩ | ⟨ha,hb⟩ | ⟨ha,hb,h⟩
  · rcases g with ⟨_,_,g⟩ | ⟨_,hc'⟩ | ⟨hb',_⟩
    · exact (lt_asymm h ((s.order_third _).mp g)).elim
    · have := ha.1; have := hb.1; have := hc'.1
      omega
    · exact (hb'.1 hb.1).elim
  · rcases g with ⟨hb',_⟩ | ⟨hb',_⟩ | ⟨_,hd,_⟩
    · exact (hb.1 hb'.1).elim
    · exact (hb.1 hb'.1).elim
    · apply first _ hd
      have := ha.1; have := hb.2; have := hd.2
      unfold primary
      omega
  · rcases g with ⟨hb',_⟩ | ⟨hb',_⟩ | ⟨_,_,g⟩
    · exact (hb.1 hb'.1).elim
    · exact (hb.1 hb'.1).elim
    · exact (binary_no_three h g).elim

theorem resolve (hab : pos N e a < pos N e b) (hb : pos N e b < cut N)
    (hc : cut N ≤ pos N e (2*b-a)) : Before e (back N) (3*b-2*a) (2*b-a) := by
  obtain ⟨k,s⟩ := split_exists (show a ≠ b from fun he => hab.ne (congrArg _ he))
  refine reverse.mpr ⟨?_,?_,s.last.ne⟩
  · intro h
    have hg := (s.order_last e).mp h
    have hn := mt old.mpr (not_lt_of_ge hc)
    rcases pair hab hb with ⟨_,_,h⟩ | ⟨ha,hb⟩ | ⟨ha,hb,_⟩
    · exact (lt_asymm h hg).elim
    · unfold primary at ha
      unfold secondary at hb
      change (2*b-a)%3 ≠ 0 ∧ (2*b-a).natAbs ≤ 5*N
      omega
    · unfold primary secondary at hn
      unfold secondary at ha hb
      change (2*b-a)%3 ≠ 0 ∧ (2*b-a).natAbs ≤ 5*N
      omega
  · intro h
    rcases pair hab hb with ⟨ha,_⟩ | ⟨ha,_⟩ | ⟨_,_,h'⟩
    · have := ha.1
      change ¬ ((3*b-2*a)%3 ≠ 0 ∧ (3*b-2*a).natAbs ≤ 5*N)
      omega
    · have := ha.1
      change ¬ ((3*b-2*a)%3 ≠ 0 ∧ (3*b-2*a).natAbs ≤ 5*N)
      omega
    · exact (lt_asymm h ((s.order_last e).mpr h')).elim

theorem test (N : ℕ) (e : Preference) : Test (pos N e) (cut N) e (back N) := by
  refine ⟨closed N e,?_,?_⟩
  · intro x y hd
    have hc : 2*(2*x-y)-(3*x-2*y) = x := by omega
    have ht := resolve hd.1 hd.2.1 (by rw [hc]; exact hd.2.2.1)
    rwa [hc,show 3*(2*x-y)-2*(3*x-2*y) = y by omega] at ht
  · rintro x b ⟨a,ha,hb,_,_,he,_⟩ hx
    have ha' := old.mp ha
    have hb' := mt old.mpr (not_lt_of_ge hb)
    unfold primary secondary at ha' hb'
    change x%3 ≠ 0 ∧ x.natAbs ≤ 5*N at hx
    change b%3 ≠ 0 ∧ b.natAbs ≤ 5*N
    omega

end Erdos195.Fold.Shield

namespace Erdos195.Fold

/-- Arbitrary coverage is possible, with the preference fixed in
advance, provided the old words need not be nested. -/
theorem arbitrary_coverage (N : ℕ) (e : Preference) :
    ∃ (p : Ranking) (n : ℕ), Function.Injective p ∧
      (∀ x : ℤ, x.natAbs ≤ N → p x < n) ∧
      (∀ x : ℤ, p x < n → x.natAbs ≤ 3*N) ∧ Pass p n e := by
  refine ⟨Shield.pos N e,Shield.cut N,Shield.inj _ _,?_,?_,(Shield.test N e).pass⟩
  · intro x hx
    rw [Shield.old]
    unfold Shield.primary Shield.secondary
    omega
  · intro x hx
    rw [Shield.old] at hx
    unfold Shield.primary Shield.secondary at hx
    omega

end Erdos195.Fold
