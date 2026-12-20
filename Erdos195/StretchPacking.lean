import Erdos195.StretchMinimax

/-!
# Sharp packing and sharp covering for ternary cuts
-/

namespace Erdos195.Stretch.Tree

variable {X : Set ℤ} {k : ℕ}

theorem head (X : Set ℤ) (a : ℤ) (n : ℕ) :
    tally X a (n+1) = hit X a + tally X (a+1) n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,ih,Nat.cast_succ,← add_assoc]
    conv_rhs => rw [tally]
    rw [add_right_comm a 1,add_assoc]

theorem invariant (X : Set ℤ) (k : ℕ) (a : ℤ) (n : ℕ) :
    tally (shadow X k) (a+n) (3^k) = tally (shadow X k) a (3^k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := head (shadow X k) (a+n) (3^k)
    rw [tally,Nat.cast_pow,Nat.cast_ofNat] at hh
    have hg : a+n+3^k ∈ shadow X k ↔ a+n ∈ shadow X k := by
      simp only [shadow,Set.mem_ofPred_eq,Int.add_emod_right]
    have he : hit (shadow X k) (a+n+3^k) = hit (shadow X k) (a+n) := by
      by_cases hp : a+n ∈ shadow X k
      · simp [hit,hp,hg.mpr hp]
      · simp [hit,hp,mt hg.mp hp]
    rw [Nat.cast_succ,← add_assoc]
    omega

theorem quota (k : ℕ) : worst k (3^k) = 2^k := by
  have he : count k (-(3^k)) = -(2^k) := by
    have h : spread k (-(2^k)) = -(3^k) := by simpa using Stretch.period k 0 (-1)
    have h₁ := (adjoint k (-(3^k)) (-(2^k))).mpr h.ge
    have h₂ : ¬ count k (-(3^k)) ≤ -(2^k)-1 := by
      rw [adjoint]
      have := mono k (show -(2^k)-1 < -(2^k:ℤ) by omega)
      omega
    omega
  rw [reflected,he,neg_neg]

theorem packing (h : Trim k X) (a : ℤ) :
    tally X a (3^k) ≤ 2^k := by
  obtain ⟨b,hb,_,hl⟩ := thin h a (3^k)
  have he := invariant X k a (b-a).toNat
  rw [show a+((b-a).toNat:ℤ) = b by omega] at he
  rw [he,Nat.cast_pow,Nat.cast_ofNat,quota] at hl
  exact (tally_le (Y := shadow X k) (fun x hx => ⟨x,hx,rfl⟩) _ _).trans hl

theorem sharp (k : ℕ) (a : ℤ) :
    tally (Set.range (spread k)) a (3^k) = 2^k := by
  have hl := dense k a (3^k)
  rw [Nat.cast_pow,Nat.cast_ofNat,quota] at hl
  exact le_antisymm (packing (fun _ h => early h) a) hl

/-- The gap threshold is optimal even for nonperiodic competitors. -/
theorem covering (k n : ℕ) :
    (∃ X : Set ℤ, Trim k X ∧ ∃ a : ℤ, ∀ b : ℤ, a ≤ b → b < a+3^k →
      0 < tally X b n) ↔ gap k ≤ n := by
  constructor
  · rintro ⟨X,hX,a,ha⟩
    obtain ⟨b,hb,hu,hl⟩ := sparse hX a n
    exact (positive_iff _ _).mp ((ha b hb hu).trans_le hl)
  · intro hn
    exact ⟨Set.range (spread k),fun _ h => early h,0,fun b _ _ =>
      ((positive_iff k n).mpr hn).trans_le (dense k b n)⟩

end Erdos195.Stretch.Tree
