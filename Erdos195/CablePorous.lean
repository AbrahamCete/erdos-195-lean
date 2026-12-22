import Erdos195.CableClass

/-! # Uniform arithmetic holes and exact finite residue bounds -/

namespace Erdos195.Cable
open Finset

/-- Every arithmetic cylinder has a whole child of good anchors. -/
def Porous (k : ℕ) (P : ℕ → Prop) :=
  ∀ d a : ℕ, a < d → ∃ r : Fin (k+1),
    ∀ b : ℕ, b % (k+1) = r.val → P (a+d*b)

variable {P R : ℕ → Prop} {k d : ℕ}

theorem Porous.mono (h : Porous k P) (v : ∀ a, P a → R a) : Porous k R := by
  intro d a l
  obtain ⟨r,g⟩ := h d a l
  exact ⟨r,fun b e => v _ (g b e)⟩

/-- All exceptional anchors, even when infinitely many, lie in a bounded
number of classes. This is stronger than a bound on a single interval. -/
theorem Porous.cover (h : Porous k P) (j : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ k^j ∧ ∀ x : ℕ, ¬P x → x % ((k+1)^j) ∈ S := by
  classical
  induction j with
  | zero => exact ⟨{0},by simp,by simp [Nat.mod_one]⟩
  | succ j ih =>
    obtain ⟨S,cap,mem⟩ := ih
    let d := (k+1)^j
    have dp : 0 < d := by unfold d;positivity
    have c (a : ℕ) : ∃ r : Fin (k+1), a < d →
        ∀ b : ℕ, b % (k+1) = r.val → P (a+d*b) := by
      by_cases z : a < d
      · obtain ⟨r,p⟩ := h d a z
        exact ⟨r,fun _ => p⟩
      exact ⟨⟨0,by omega⟩,fun v => False.elim (z v)⟩
    choose r f using c
    let kids (a : ℕ) := ((range (k+1)).erase (r a).val).image fun t => a+d*t
    have price (a : ℕ) : (kids a).card ≤ k := by
      refine card_image_le.trans ?_
      rw [card_erase_of_mem (mem_range.mpr (r a).isLt),card_range];omega
    refine ⟨S.biUnion kids,?_,fun x v => ?_⟩
    · calc
        _ ≤ ∑ a ∈ S, (kids a).card := card_biUnion_le
        _ ≤ ∑ _ ∈ S, k := sum_le_sum fun i _ => price i
        _ = S.card*k := by simp
        _ ≤ _ := by rw [pow_succ];gcongr
    have z : x/d % (k+1) ≠ (r (x%d)).val := by
      intro q
      have g := f _ (Nat.mod_lt x dp) _ q
      rw [Nat.mod_add_div] at g
      exact v g
    rw [pow_succ,Nat.mod_mul]
    exact mem_biUnion.mpr ⟨_,mem x v,
      mem_image.mpr ⟨_,mem_erase.mpr ⟨z,mem_range.mpr (Nat.mod_lt _ (by omega))⟩,rfl⟩⟩

theorem Porous.unique (h : Porous 1 P) {x y : ℕ} (a : ¬P x) (b : ¬P y) : x = y := by
  let j := x+y+1
  obtain ⟨S,c,f⟩ := h.cover j
  rw [one_pow] at c
  have g := card_le_one.mp c _ (f _ a) _ (f _ b)
  have := Nat.lt_pow_self (n := j) (show 1 < 1+1 by decide)
  rw [Nat.mod_eq_of_lt (by unfold j at *;omega : x < (1+1)^j),
      Nat.mod_eq_of_lt (by unfold j at *;omega : y < (1+1)^j)] at g
  exact g

end Erdos195.Cable
