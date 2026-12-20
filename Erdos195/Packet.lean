import Erdos195.Bridge

/-!
# A finite one-ray problem

Only the first **two** entries of an ordered four are tested against the
packet. The trial tail puts negative integers first in decreasing binary
order, then missing nonnegative integers in increasing binary order.
No downward-closure condition and no sorting of the packet are required.
-/

namespace Erdos195.Packets

open Ray

/-- Only the restrictions of `r` and `e` to finitely many arguments matter. -/
structure Data where
  S : Set ℤ
  r : Ranking
  e : Preference
  cap : ℕ
  bounded : ∀ x ∈ S, 0 ≤ x ∧ x ≤ cap ∧ r x < cap
  inj : Set.InjOn r S

variable {p : Data} {x y a b c d : ℤ}

theorem Data.finite (p : Data) : p.S.Finite :=
  (Set.finite_Icc 0 (p.cap:ℤ)).subset fun x h =>
    ⟨(p.bounded x h).1,(p.bounded x h).2.1⟩

def Covers (p : Data) (n : ℕ) : Prop := ∀ x : ℤ, 0 ≤ x → x < n → x ∈ p.S

/-- `d` precedes `c` in the proposed tail. -/
def Tail (e : Preference) (c d : ℤ) : Prop :=
  (c < 0 ∧ d < 0 ∧ code e c < code e d) ∨ (0 ≤ c ∧ d < 0) ∨
    (0 ≤ c ∧ 0 ≤ d ∧ code e d < code e c)

/-- A pair ending at `b` cannot be followed by `c,d`, in that order. -/
def Rebuff (p : Data) (b c d : ℤ) : Prop :=
  (c ∈ p.S ∧ p.r c < p.r b) ∨
  (d ∈ p.S ∧ (c ∈ p.S → p.r d < p.r c)) ∨
  (c ∉ p.S ∧ d ∉ p.S ∧ Tail p.e c d)

def Packet (p : Data) : Prop :=
  ∀ a ∈ p.S, ∀ b ∈ p.S, p.r a < p.r b → Rebuff p b (2*b-a) (3*b-2*a)

/-- The only unsupplied premise in the finite packet reduction. -/
def Cofinal : Prop := ∀ n : ℕ, ∃ p : Data, Covers p n ∧ Packet p

/-- Markers are entries in earlier stages, not necessarily in the packet. -/
def Service (p : Data) (A : Set ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ p.S, a ≠ b → 0 ≤ 2*b-a → 0 ≤ 3*b-2*a →
    Rebuff p b (2*b-a) (3*b-2*a)

/-- A prescribed initial binary tree, shared by packet and trial tail. -/
structure Aligned (p : Data) (q : Preference) (k : ℕ) : Prop where
  same : ∀ j, j < k → p.e j = q j
  sorted : ∀ {j}, j < k → ∀ {x y}, x ∈ p.S → y ∈ p.S → Split j x y →
    code q x < code q y → p.r x < p.r y

def sub (q : Preference) (j : ℤ) : Preference := fun k r => q (k+1) (2*r+j)

def combine (q : Preference) (C : ℤ → Data) : Preference
  | 0 => q 0
  | k+1 => fun r => (C (r%2)).e k (r/2)

def Fast (q : Preference) (x : ℤ) : Prop := x%2 = q 0 0 % 2

instance (q : Preference) (x : ℤ) : Decidable (Fast q x) :=
  inferInstanceAs (Decidable (x%2 = q 0 0 % 2))

variable {q : Preference} {C : ℤ → Data} {j : ℤ}

theorem root_lt (q : Preference) (h : x%2 ≠ y%2) :
    code q x < code q y ↔ Fast q x := by
  simpa [Fast, bit] using code_split q 0 0 h

theorem child_lt (q : Preference) (hj : 0 ≤ j) (hj' : j < 2) (x y : ℤ) :
    code q (2*x+j) < code q (2*y+j) ↔ code (sub q j) x < code (sub q j) y := by
  by_cases h : x = y
  · subst y
    exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  obtain ⟨k,r,u,v,hr,hr',hd,rfl,rfl⟩ := first_split x y h
  have he (z : ℤ) : 2*(2^k*z+r)+j = 2^(k+1)*z+(2*r+j) := by rw [pow_succ]; ring
  rw [he, he, code_split _ _ _ hd, code_split _ _ _ hd,
    bit_canonical _ k hr hr', bit_canonical _ (k+1) (by omega) (by rw [pow_succ]; omega)]
  rfl

theorem sub_combine (q : Preference) (C : ℤ → Data) (hj : 0 ≤ j) (hj' : j < 2) :
    sub (combine q C) j = (C j).e := by
  funext k r
  simp only [sub, combine, show (2*r+j)%2 = j by omega, show (2*r+j)/2 = r by omega]

theorem tail_lift (q : Preference) (C : ℤ → Data) (hj : 0 ≤ j) (hj' : j < 2) :
    Tail (combine q C) (2*c+j) (2*d+j) ↔ Tail (C j).e c d := by
  unfold Tail
  rw [child_lt _ hj hj', child_lt _ hj hj', sub_combine _ _ hj hj']
  simp only [show 2*c+j < 0 ↔ c < 0 by omega, show 2*d+j < 0 ↔ d < 0 by omega,
    show 0 ≤ 2*c+j ↔ 0 ≤ c by omega, show 0 ≤ 2*d+j ↔ 0 ≤ d by omega]

theorem split_down {k : ℕ} (s : Split (k+1) x y) :
    x%2 = y%2 ∧ Split k (x/2) (y/2) := by
  obtain ⟨r,u,v,hr,hr',hd,rfl,rfl⟩ := s
  rw [pow_succ] at hr' ⊢
  rw [show (2:ℤ)^k*2*u = 2*(2^k*u) by ring, show (2:ℤ)^k*2*v = 2*(2^k*v) by ring]
  exact ⟨by omega,r/2,u,v,by omega,by omega,hd,by omega,by omega⟩

def ceiling (C : ℤ → Data) : ℕ := max (C 0).cap (C 1).cap

theorem ceiling_le (C : ℤ → Data) (x : ℤ) : (C (x%2)).cap ≤ ceiling C := by
  rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [h, ceiling]

def offset (q : Preference) (C : ℤ → Data) (j : ℤ) : ℕ :=
  if j = q 0 0 % 2 then 0 else ceiling C

/-- Concatenation of independently scaled even and odd packets. -/
def join (q : Preference) (C : ℤ → Data) : Data where
  S := {x | x/2 ∈ (C (x%2)).S}
  r := fun x => offset q C (x%2) + (C (x%2)).r (x/2)
  e := combine q C
  cap := 2*ceiling C + 1
  bounded := by
    intro x hx
    have := (C (x%2)).bounded (x/2) hx
    have := ceiling_le C x
    unfold offset
    split <;> omega
  inj := by
    intro x hx y hy he
    have hb := (C (x%2)).bounded (x/2) hx
    have hb' := (C (y%2)).bounded (y/2) hy
    have h₁ := ceiling_le C x
    have h₂ := ceiling_le C y
    dsimp only at he
    have hp : x%2 = y%2 := by
      simp only [offset] at he
      split_ifs at he <;> omega
    change x/2 ∈ (C (x%2)).S at hx
    rw [hp] at hx he
    have := (C (y%2)).inj hx hy (Nat.add_left_cancel he)
    omega

theorem mem_lift (q : Preference) (C : ℤ → Data) (hj : 0 ≤ j) (hj' : j < 2) (x : ℤ) :
    2*x+j ∈ (join q C).S ↔ x ∈ (C j).S := by
  change (2*x+j)/2 ∈ (C ((2*x+j)%2)).S ↔ _
  rw [show (2*x+j)%2 = j by omega, show (2*x+j)/2 = x by omega]

theorem rank_lift (q : Preference) (C : ℤ → Data) (hj : 0 ≤ j) (hj' : j < 2) (x y : ℤ) :
    (join q C).r (2*x+j) < (join q C).r (2*y+j) ↔ (C j).r x < (C j).r y := by
  simp only [join, show (2*x+j)%2 = j by omega, show (2*x+j)/2 = x by omega,
    show (2*y+j)%2 = j by omega, show (2*y+j)/2 = y by omega, add_lt_add_iff_left]

theorem rebuff_lift (q : Preference) (C : ℤ → Data) (hj : 0 ≤ j) (hj' : j < 2)
    (h : Rebuff (C j) b (2*b-a) (3*b-2*a)) :
    Rebuff (join q C) (2*b+j) (2*(2*b+j)-(2*a+j)) (3*(2*b+j)-2*(2*a+j)) := by
  rw [show 2*(2*b+j)-(2*a+j) = 2*(2*b-a)+j by ring,
      show 3*(2*b+j)-2*(2*a+j) = 2*(3*b-2*a)+j by ring]
  unfold Rebuff
  simp only [mem_lift q C hj hj', rank_lift q C hj hj', show (join q C).e = combine q C from rfl,
    tail_lift q C hj hj']
  exact h

theorem fast_first (hx : x ∈ (join q C).S) (hy : y ∈ (join q C).S)
    (hd : x%2 ≠ y%2) : (join q C).r x < (join q C).r y ↔ Fast q x := by
  have hb := (C (x%2)).bounded (x/2) hx
  have hb' := (C (y%2)).bounded (y/2) hy
  have := ceiling_le C x
  have := ceiling_le C y
  simp only [join, offset, Fast]
  split_ifs <;> omega

end Erdos195.Packets
