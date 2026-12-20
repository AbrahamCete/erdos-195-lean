import Erdos195.PrismOrder
import Erdos195.Mantissa
import Erdos195.Enumerate
import Mathlib.Data.Int.Interval

/-! # Exact nested interval cuts with independently chosen internal orders -/

namespace Erdos195.Prism
open Mantissa

structure Ladder where
  R : ℕ → ℕ
  start : 0 < R 0
  gap : ∀ i, 5 * R i ≤ R (i+1)

def Cuts (R : ℕ → ℕ) (f : ℕ ≃ ℤ) : Prop :=
  ∀ i x, f.symm x < 2 * R i ↔ -(R i : ℤ) ≤ x ∧ x < R i

namespace Ladder
variable (L : Ladder) {i j : ℕ} {a b : ℤ}

theorem big (i : ℕ) : i < L.R i := by
  induction i with
  | zero => exact L.start
  | succ i ih => have := L.gap i; omega

theorem mono : Monotone L.R :=
  monotone_nat_of_le_succ (fun i => by have := L.gap i; omega)

def slot (x : ℤ) : ℕ := Nat.find (show ∃ i, mag x < L.R i from ⟨_, L.big _⟩)

theorem here (x : ℤ) : mag x < L.R (L.slot x) :=
  Nat.find_spec (show ∃ i, mag x < L.R i from ⟨_, L.big _⟩)

theorem slot_le (x : ℤ) (i : ℕ) : L.slot x ≤ i ↔ mag x < L.R i :=
  ⟨fun h => (L.here x).trans_le (L.mono h),
    Nat.find_min' (show ∃ i, mag x < L.R i from ⟨_, L.big _⟩)⟩

theorem bounded (i : ℕ) : {x | L.slot x ≤ i}.Finite :=
  (Set.finite_Ico (-(L.R i : ℤ)) (L.R i)).subset
    (fun x hx => mag_lt.mp ((L.slot_le x i).mp hx))

variable (Q : ℕ → Line)

private def lane (i : ℕ) (x : ℤ) := {y | L.slot y = i ∧ (Q i).lt y x}

private theorem grows (ha : L.slot a = i) (h : (Q i).lt a b) :
    (L.lane Q i a).ncard < (L.lane Q i b).ncard := by
  have hs : L.lane Q i a ⊆ L.lane Q i b :=
    fun _ hy => ⟨hy.1, (Q i).trans hy.2 h⟩
  exact Set.ncard_lt_ncard
    ((Set.ssubset_iff_of_subset hs).mpr ⟨a, ⟨ha,h⟩, fun hy => (Q i).irrefl a hy.2⟩)
    ((L.bounded i).subset (fun _ hy => hy.1.le))

private noncomputable def pos (x : ℤ) : Lex (ℕ × ℕ) :=
  toLex (L.slot x, (L.lane Q (L.slot x) x).ncard)

private theorem before (h : L.pos Q a < L.pos Q b) :
    L.slot a ≤ L.slot b ∧ (L.slot a = L.slot b → (Q (L.slot b)).lt a b) := by
  rcases Prod.Lex.lt_iff.mp h with h | ⟨he,h⟩
  · exact ⟨h.le, fun g => False.elim (ne_of_lt h g)⟩
  refine ⟨he.le, fun _ => ?_⟩
  change (L.lane Q (L.slot a) a).ncard < (L.lane Q (L.slot b) b).ncard at h
  change L.slot a = L.slot b at he
  rw [he] at h
  by_cases hab : a = b
  · subst b
    exact (lt_irrefl _ h).elim
  exact ((Q _).total hab).resolve_right (fun g => lt_asymm h (L.grows Q rfl g))

private theorem inj : Function.Injective (L.pos Q) := by
  intro a b h
  have g : (L.slot a, (L.lane Q (L.slot a) a).ncard) =
      (L.slot b, (L.lane Q (L.slot b) b).ncard) := congrArg ofLex h
  obtain ⟨he,hg⟩ := Prod.mk.inj g
  rw [he] at hg
  by_contra hn
  rcases (Q (L.slot b)).total hn with hu | hu
  · exact ne_of_lt (L.grows Q he hu) hg
  · exact ne_of_lt (L.grows Q rfl hu) hg.symm

def Follows (f : ℕ ≃ ℤ) : Prop :=
  ∀ {a b}, f.symm a < f.symm b →
    L.slot a ≤ L.slot b ∧ (L.slot a = L.slot b → (Q (L.slot b)).lt a b)

theorem realize : ∃ f : ℕ ≃ ℤ, L.Follows Q f := by
  obtain ⟨f, hf⟩ := enumerate_key (L.pos Q) (L.inj Q) (fun x =>
    (L.bounded (L.slot x)).subset (fun _ hy => (L.before Q hy).1))
  refine ⟨f, fun {a b} h => ?_⟩
  apply L.before Q
  simpa using hf h

theorem cuts {f : ℕ ≃ ℤ} (hf : L.Follows Q f) : Cuts L.R f := by
  intro i x
  let R := L.R i
  let I := Finset.Ico (-(R:ℤ)) R
  have card : I.card = 2*R := by unfold I; rw [Int.card_Ico]; omega
  have mem (y : ℤ) : y ∈ I ↔ L.slot y ≤ i :=
    Finset.mem_Ico.trans (mag_lt.symm.trans (L.slot_le y i).symm)
  have back (y z : ℤ) (hy : y ∈ I) (hz : z ∉ I) : f.symm y < f.symm z := by
    rcases lt_trichotomy (f.symm y) (f.symm z) with h | h | h
    · exact h
    · exact (hz (f.symm.injective h ▸ hy)).elim
    · exact (hz ((mem z).mpr ((hf h).1.trans ((mem y).mp hy)))).elim
  change f.symm x < 2*R ↔ _
  rw [← show x ∈ I ↔ -(R : ℤ) ≤ x ∧ x < R from Finset.mem_Ico]
  constructor
  · intro hm
    by_contra h
    have hs : I.map f.symm.toEmbedding ⊆ Finset.range (f.symm x) := by
      intro k hk
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hk
      exact Finset.mem_range.mpr (back _ _ hy h)
    have hh := Finset.card_le_card hs
    rw [Finset.card_map, Finset.card_range, card] at hh
    exact not_lt.mpr hh hm
  · intro hx
    have hs : (Finset.range (f.symm x+1)).map f.toEmbedding ⊆ I := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hy
      by_contra h
      have he := back _ _ hx h
      change f.symm x < f.symm (f k) at he
      rw [f.symm_apply_apply] at he
      have := Finset.mem_range.mp hk
      omega
    have hh := Finset.card_le_card hs
    rw [Finset.card_map, Finset.card_range, card] at hh
    exact hh

end Ladder
end Erdos195.Prism
