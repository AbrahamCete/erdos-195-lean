import Erdos195.LoomRank

/-!
# When the clock has no unused times

At every state require (i) every time to be a child slot; (ii) a
finite address for the first visit; (iii) a finite split between
the first two visits. There is no uniform bound on either depth.
These tests concern slots 0 and 1 alone after verifying coverage.
-/

namespace Erdos195.Loom.Machine

variable {ι : Type} (s : Machine ι)

def Full : Prop := ∀ a n, ∃ j m, Bit j ∧ s.slot a j m = n

/-- Following the first slot reaches a local zero in finite depth. -/
inductive Start : ι → Prop
  | here {a} : s.seed a = 0 → Start a
  | down {a j} : Bit j → s.slot a j 0 = 0 → Start (s.go a j) → Start a

/-- An edge goes down exactly while one child still owns both first slots. -/
def Link (b a : ι) := ∃ j, Bit j ∧ s.slot a j 1 = 1 ∧ s.go a j = b

theorem grow (a : ι) {j : ℤ} (h : Bit j) (n : ℕ) : n ≤ s.slot a j n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have : s.slot a j n < s.slot a j (n+1) := s.strict a h (Nat.lt_succ_self n)
    omega

theorem anchored (a : ι) {j : ℤ} (h : Bit j) {n : ℕ} (e : s.slot a j n = n)
    {k : ℕ} (b : k ≤ n) : s.slot a j k = k := by
  induction n with
  | zero => rwa [show k = 0 by omega]
  | succ n ih =>
    by_cases w : k = n+1
    · rwa [w]
    have : s.slot a j n < s.slot a j (n+1) := s.strict a h (Nat.lt_succ_self n)
    have := s.grow a h n
    exact ih (by omega) (by omega)

theorem first_iff (a : ι) : s.Start a ↔ ∃ x, s.rank a x = 0 := by
  constructor
  · intro h
    induction h with
    | here h => exact ⟨0, (s.zero _).trans h⟩
    | @down a j g h _ ih =>
      obtain ⟨x,e⟩ := ih
      exact ⟨j-2*x,by rw [s.lift _ g,e,h]⟩
  rintro ⟨x,h⟩
  suffices aux : ∀ (n : ℕ) (u : ι) (y : ℤ), weight y ≤ n → s.rank u y = 0 → s.Start u by
    exact aux _ _ _ le_rfl h
  intro n
  induction n with
  | zero =>
    intro u y b e
    have z : y = 0 := by unfold weight at b; split_ifs at b <;> omega
    rw [z,s.zero] at e
    exact .here e
  | succ n ih =>
    intro u y b e
    by_cases z : y = 0
    · rw [z,s.zero] at e
      exact .here e
    have := falls z
    rw [s.unfold_rank] at e
    have w := s.grow u (bit y) (s.rank (s.go u (y%2)) (tail y))
    have v : s.rank (s.go u (y%2)) (tail y) = 0 := by omega
    rw [v] at e
    exact .down (bit y) e (ih _ _ (by omega) v)

theorem split_of_onto (e : ∀ a, Function.Surjective (s.rank a)) :
    WellFounded s.Link := by
  have aux (n : ℕ) (a : ι) (x y : ℤ) (b : (x-y).natAbs ≤ n)
      (u : s.rank a x = 0) (v : s.rank a y = 1) : Acc s.Link a := by
    induction n generalizing a x y with
    | zero =>
      rw [show x = y by omega] at u
      omega
    | succ n ih =>
      refine .intro a ?_
      rintro _ ⟨j,h,g,rfl⟩
      obtain ⟨z,p⟩ := e (s.go a j) 0
      obtain ⟨w,q⟩ := e (s.go a j) 1
      have f : j-2*z = x := s.injective a (by
        rw [s.lift a h,p,s.anchored a h g (by decide : 0 ≤ 1),u])
      have l : j-2*w = y := s.injective a (by rw [s.lift a h,q,g,v])
      have ne : x ≠ y := by intro eq; rw [eq] at u; omega
      exact ih _ _ _ (by omega) p q
  refine ⟨fun a => ?_⟩
  obtain ⟨x,h⟩ := e a 0
  obtain ⟨y,g⟩ := e a 1
  exact aux _ a x y le_rfl h g

theorem onto_iff :
    (∀ a, Function.Surjective (s.rank a)) ↔
      s.Full ∧ (∀ a, s.Start a) ∧ WellFounded s.Link := by
  constructor
  · intro e
    refine ⟨?_,fun a => (s.first_iff a).mpr (e a 0),s.split_of_onto e⟩
    intro a n
    obtain ⟨x,h⟩ := e a n
    exact ⟨_,_,bit x,(s.unfold_rank a x).symm.trans h⟩
  rintro ⟨F,S,W⟩
  suffices get : ∀ n a, ∃ x, s.rank a x = n from fun a n => get n a
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · subst n
      exact fun a => (s.first_iff a).mp (S a)
    intro a
    refine W.induction (C := fun u => ∃ x, s.rank u x = n) a ?_
    intro u step
    obtain ⟨j,m,g,e⟩ := F u n
    have v : m ≤ n := (s.grow u g m).trans_eq e
    have w : ∃ x, s.rank (s.go u j) x = m := by
      rcases v.eq_or_lt with rfl|b
      · exact step _ ⟨j,g,s.anchored u g e (by omega),rfl⟩
      exact ih _ b _
    obtain ⟨x,r⟩ := w
    exact ⟨j-2*x,by rw [s.lift _ g x,r,e]⟩

end Erdos195.Loom.Machine
