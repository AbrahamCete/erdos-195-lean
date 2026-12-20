import Erdos195.FC
import Mathlib.Order.Interval.Finset.Nat

/-! # Finite cuts of an integer ranking

Ranks need only be injective. This is useful because passing to one dyadic
residue class preserves the original ranks, but leaves gaps in their range.
No assumption on ranks beyond the cut is made in the finite lemmas.
-/

namespace Erdos195

abbrev Ranking := ℤ → ℕ

/-- The order on one dyadic residue class, using integer coordinates there. -/
def zoom (p : Ranking) (k : ℕ) (r : ℤ) : Ranking :=
  fun x => p ((2 : ℤ)^k * x + r)

/-- The immediate child with residue `i` modulo two. -/
def child (p : Ranking) (i : ℤ) : Ranking := fun x => p (2*x+i)

def AtNodes (P : Ranking → Prop) (p : Ranking) : Prop :=
  ∀ k r, P (zoom p k r)

variable {p : Ranking} {n : ℕ}

theorem AtNodes.root {P : Ranking → Prop} (h : AtNodes P p) : P p := by
  have he : zoom p 0 0 = p := by funext x; simp [zoom]
  rw [← he]
  exact h 0 0

theorem AtNodes.descend {P : Ranking → Prop} (h : AtNodes P p) (i : ℤ) :
    AtNodes P (child p i) := by
  intro k r
  have he : zoom (child p i) k r = zoom p (k+1) (2*r+i) := by
    funext x
    unfold zoom child
    congr 1
    ring
  rw [he]
  exact h _ _

theorem child_inj (hp : Function.Injective p) (i : ℤ) :
    Function.Injective (child p i) := by
  intro x y he
  have := hp (show p (2*x+i) = p (2*y+i) from he)
  omega

theorem zoom_inj (hp : Function.Injective p) (k : ℕ) (r : ℤ) :
    Function.Injective (zoom p k r) := by
  intro x y he
  have h := add_right_cancel (hp (show p ((2:ℤ)^k*x+r) = p ((2:ℤ)^k*y+r) from he))
  exact mul_left_cancel₀ (by positivity : (2:ℤ)^k ≠ 0) h

/-- Every old triple has already received its fourth term in reverse order. -/
def Closed (p : Ranking) (n : ℕ) : Prop :=
  ∀ a b, p a < p b → p b < p (2*b-a) → p (2*b-a) < n →
    p (3*b-2*a) < p (2*b-a)

/-- This pair requires the tail to put the bit of `b` first at the root. -/
def Exposed (p : Ranking) (n : ℕ) (a b : ℤ) : Prop :=
  a % 2 ≠ b % 2 ∧ p a < p b ∧ p b < n ∧ n ≤ p (2*b-a) ∧ n ≤ p (3*b-2*a)

/-- No exposed pair ends in this bit. -/
def Quiet (p : Ranking) (n : ℕ) (j : ℤ) : Prop :=
  ∀ a b, b % 2 = j → ¬ Exposed p n a b

def Conflict (p : Ranking) (n : ℕ) : Prop :=
  (∃ a b, b % 2 = 0 ∧ Exposed p n a b) ∧ (∃ a b, b % 2 = 1 ∧ Exposed p n a b)

/-- A consistent binary-tail prescription at every node. The parameter `r`
is unrestricted: translating a representative just relabels the two bits. -/
def Compatible (p : Ranking) (n : ℕ) : Prop :=
  AtNodes (fun q => Quiet q n 0 ∨ Quiet q n 1) p

def Good (p : Ranking) (n : ℕ) : Prop := Closed p n ∧ Compatible p n

theorem closed_of_fourFree (hp : Function.Injective p) (h : FourFree p) (n : ℕ) :
    Closed p n :=
  fun _ _ hab hbc _ => (two_sided hp h hab hbc).2

theorem Closed.mono {m : ℕ} (h : Closed p n) (hm : m ≤ n) : Closed p m :=
  fun _ _ hab hbc hc => h _ _ hab hbc (hc.trans_le hm)

theorem Closed.zoom (h : Closed p n) (k : ℕ) (r : ℤ) :
    Closed (Erdos195.zoom p k r) n := by
  unfold Erdos195.zoom
  intro a b hab hbc hc
  have hh := h ((2:ℤ)^k*a+r) ((2:ℤ)^k*b+r) hab
  rw [show 2*((2:ℤ)^k*b+r) - ((2:ℤ)^k*a+r) = (2:ℤ)^k*(2*b-a)+r by ring,
      show 3*((2:ℤ)^k*b+r) - 2*((2:ℤ)^k*a+r) = (2:ℤ)^k*(3*b-2*a)+r by ring] at hh
  exact hh hbc hc

theorem Good.descend (h : Good p n) (i : ℤ) : Good (child p i) n := by
  refine ⟨?_, AtNodes.descend h.2 i⟩
  have he : child p i = zoom p 1 i := by funext x; simp [zoom, child]
  rw [he]
  exact h.1.zoom 1 i

theorem conflict_iff : Conflict p n ↔ ¬ (Quiet p n 0 ∨ Quiet p n 1) := by
  simp [Quiet, Conflict]

theorem not_compatible_of_conflict (k : ℕ) (r : ℤ) (h : Conflict (zoom p k r) n) :
    ¬ Compatible p n := fun hc => conflict_iff.mp h (hc k r)

/-- A closed cut with no exposure ending in `b` must resolve a pair by
putting its reflection first, or by including the fourth term. -/
theorem resolve_pair (hp : Function.Injective p) (hc : Closed p n)
    {a b : ℤ} (hq : Quiet p n (b % 2)) (hd : a % 2 ≠ b % 2)
    (hab : p a < p b) (hb : p b < n) :
    p (2*b-a) < p b ∨ p (3*b-2*a) < n := by
  by_cases h : p (2*b-a) < p b
  · exact Or.inl h
  right
  have hbc : p b < p (2*b-a) := lt_of_le_of_ne (le_of_not_gt h) (fun he => by
    have := hp he
    omega)
  by_cases hcn : p (2*b-a) < n
  · exact (hc a b hab hbc hcn).trans hcn
  exact lt_of_not_ge (fun hn => hq a b rfl ⟨hd, hab, hb, le_of_not_gt hcn, hn⟩)

/-- The absolute record in one parity at a finite cut. -/
def RecordAt (p : Ranking) (n : ℕ) (b : ℤ) : Prop :=
  p b < n ∧ ∀ y : ℤ, y % 2 = b % 2 → p y < n → y.natAbs ≤ b.natAbs

/-- An extremal record on the side without a live demand. -/
def Pivot (p : Ranking) (n : ℕ) (b : ℤ) : Prop :=
  RecordAt p n b ∧ Quiet p n (b % 2)

theorem finite_pre (hp : Function.Injective p) (n : ℕ) : {x | p x < n}.Finite :=
  (Set.finite_Iio n).preimage hp.injOn

theorem max_abs (hp : Function.Injective p) (n : ℕ) (P : ℤ → Prop)
    (hs : ∃ x, p x < n ∧ P x) :
    ∃ b, (p b < n ∧ P b) ∧ ∀ y : ℤ, p y < n → P y → y.natAbs ≤ b.natAbs := by
  classical
  have hf : {x | p x < n ∧ P x}.Finite :=
    (finite_pre hp n).subset (fun _ hx => hx.1)
  have he : hf.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨x, hf.mem_toFinset.mpr hx⟩
  obtain ⟨b, hb, hm⟩ := Finset.exists_max_image hf.toFinset Int.natAbs he
  exact ⟨b, hf.mem_toFinset.mp hb,
    fun y hy hpy => hm y (hf.mem_toFinset.mpr ⟨hy, hpy⟩)⟩

theorem record_exists (hp : Function.Injective p) {x : ℤ} (hx : p x < n) :
    ∃ b, RecordAt p n b ∧ b % 2 = x % 2 ∧ x.natAbs ≤ b.natAbs := by
  obtain ⟨b, ⟨hb, he⟩, hm⟩ :=
    max_abs hp n (fun y => y % 2 = x % 2) ⟨x, hx, rfl⟩
  exact ⟨b, ⟨hb, fun y hy h => hm y h (hy.trans he)⟩, he, hm x hx rfl⟩

/-- A finite rank horizon can be fenced off by a finite radius. -/
theorem radius (hp : Function.Injective p) (t : ℕ) :
    ∃ B : ℕ, ∀ x : ℤ, B ≤ x.natAbs → t ≤ p x := by
  classical
  let S := (finite_pre hp t).toFinset
  refine ⟨S.sup Int.natAbs + 1, ?_⟩
  intro x hx
  by_contra ht
  have hm : x ∈ S := (finite_pre hp t).mem_toFinset.mpr (lt_of_not_ge ht)
  exact (not_lt_of_ge (Finset.le_sup (f := Int.natAbs) hm)) hx

theorem horizon (p : Ranking) (B : ℕ) :
    ∃ t : ℕ, ∀ x : ℤ, x.natAbs ≤ B → p x < t := by
  let S := Finset.Icc (-(B:ℤ)) (B:ℤ)
  refine ⟨S.sup p + 1, ?_⟩
  intro x hx
  exact Nat.lt_succ_of_le (Finset.le_sup (f := p) (show x ∈ S from
    Finset.mem_Icc.mpr (by omega)))

/-- At every sufficiently large radius, the four low-bit representatives
on either side of zero are already strictly earlier. -/
def Ready (p : Ranking) (B : ℕ) : Prop :=
  4 < B ∧ ∀ x y : ℤ, x.natAbs ≤ 4 → B ≤ y.natAbs → p x < p y

theorem ready_exists (hp : Function.Injective p) : ∃ B, Ready p B := by
  obtain ⟨t, ht⟩ := horizon p 4
  obtain ⟨R, hR⟩ := radius hp t
  exact ⟨R+5, by omega, fun x y hx hy => (ht x hx).trans_le (hR y (by omega))⟩

end Erdos195
