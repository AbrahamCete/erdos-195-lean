import Erdos195.HarbourBurst
import Erdos195.HarbourCount

/-! # Exact criteria for reflection closure and its multiplicity relaxation -/

namespace Erdos195.Harbour

open Sieve Ray Finset

def Thin (A : Angle) (V : ℕ) (D : Set ℕ) (u : ℕ → ℕ) (e : Preference) (F : Set ℤ) :=
  ∀ k b c, Leak A V D e F k b c → u c.natAbs.log2 ≤ k

def Small (A : Angle) (V C : ℕ) (D : Set ℕ) (u : ℕ → ℕ) (e : Preference) (F : Set ℤ) :=
  ∀ c : ℤ, 0 < c → ∀ s : Finset ℤ, (∀ b ∈ s, ∃ k, Leak A V D e F k b c) →
    s.card*2^u c.natAbs.log2 ≤ C*c.natAbs

variable {A : Angle} {V C : ℕ} {D : Set ℕ} {u : ℕ → ℕ} {e : Preference}
  {F : Set ℤ} {b c : ℤ} {k : ℕ}

theorem Leak.pos (h : Leak A V D e F k b c) : 0 < c := by
  have := h.large
  have := h.next
  omega

theorem Leak.early (h : Leak A V D e F k b c) : k < c.natAbs.log2 := by
  have h₀ := h.large
  have h₁ := h.next
  have hh : 2^k ≤ (b-c).natAbs := Nat.le_of_dvd (by omega) (divides h.split le_rfl)
  have := ceiling c
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  change _ < rim c
  omega

theorem thin (hm : Monotone u) (hd : Free D u) (A : Angle) (V M : ℕ) (e : Preference) :
    ∃ F : Set ℤ, F.Finite ∧ Core F M ∧ Thin A V D u e F := by
  obtain ⟨F,hF,hc,h⟩ := close hd hm e Set.finite_empty 0 0 (finite_box M)
  refine ⟨F,hF,fun x hx hh => hc (show x.natAbs ≤ M by omega),?_⟩
  intro k b c hl
  have hp := hl.pos
  have h₀ := hl.large
  have h₁ : c.natAbs.log2 ≤ (2*c.natAbs).log2 :=
    (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans (by omega))
  by_contra! hh
  exact hl.absent (h _ hl.right _ ⟨k,hl.split,hl.order,by omega,.inr
    (.inr ⟨hl.active,.inr ⟨by omega,hh.trans_le (hm h₁)⟩⟩)⟩)

theorem Thin.small (h : Thin A V D u e F) : Small A V 1 D u e F := by
  intro c hc s hs
  let d := 2^u c.natAbs.log2
  let q (b : ℤ) := (b-c).natAbs / d
  have he (b) (hb : b ∈ s) : q b*d = (b-c).natAbs ∧ 0 < b ∧ b < c := by
    obtain ⟨k,hk⟩ := hs b hb
    have := hk.large
    have := hk.next
    exact ⟨Nat.div_mul_cancel (divides hk.split (h k b c hk)),by omega,hk.next⟩
  have hh : s.card ≤ (Icc 1 (c.natAbs/d)).card := by
    apply card_le_card_of_injOn q
    · intro b hb
      obtain ⟨hu,ha,hb'⟩ := he _ hb
      apply mem_Icc.mpr
      have h₀ : 0 < d := by unfold d; positivity
      have hpos : 0 < q b := by
        by_contra! h'
        rw [Nat.eq_zero_of_le_zero h',zero_mul] at hu
        omega
      exact ⟨hpos,(Nat.le_div_iff_mul_le h₀).mpr (by omega)⟩
    · intro b hb b' hb' hh
      obtain ⟨h₁,ha,ha'⟩ := he _ hb
      obtain ⟨h₂,hc',hc''⟩ := he _ hb'
      rw [hh] at h₁
      omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  rw [one_mul]
  exact (Nat.le_div_iff_mul_le (by positivity)).mp hh

end Erdos195.Harbour
