import Erdos195.Tape
import Erdos195.Enumerate

/-!
# Enumerating the first appearance in a sequence of finite binary batches

The supports need not be disjoint or nested. Points already ranked
are never moved. Each stage has its own full signed binary order.
-/

namespace Erdos195

structure Deck where
  S : ℕ → Set ℤ
  q : ℕ → Preference
  finite : ∀ i, (S i).Finite
  cover : ∀ x : ℤ, ∃ i, x ∈ S i

namespace Deck

open Ray

variable (p : Deck) {i : ℕ} {a b : ℤ}

noncomputable def stage (x : ℤ) := by
  classical
  exact Nat.find (p.cover x)

theorem here (x : ℤ) : x ∈ p.S (p.stage x) := by
  classical
  exact Nat.find_spec (p.cover x)

theorem first (h : a ∈ p.S i) : p.stage a ≤ i := by
  classical
  exact Nat.find_min' (p.cover a) h

noncomputable def pos (x : ℤ) : Lex (ℕ × Lex (ℕ → Bool)) :=
  toLex (p.stage x,code (p.q (p.stage x)) x)

theorem inj : Function.Injective p.pos := by
  intro x y he
  have hh : (p.stage x,code (p.q (p.stage x)) x) =
      (p.stage y,code (p.q (p.stage y)) y) := congrArg ofLex he
  obtain ⟨hl,hc⟩ := Prod.mk.inj hh
  rw [hl] at hc
  exact code_injective _ hc

theorem mono (h : p.pos a < p.pos b) : p.stage a ≤ p.stage b := by
  rcases Prod.Lex.lt_iff.mp h with h | h
  · exact h.le
  · exact h.1.le

theorem sorted (h : p.pos a < p.pos b) (ha : p.stage a = i) (hb : p.stage b = i) :
    code (p.q i) a < code (p.q i) b := by
  have hh : code (p.q (p.stage a)) a < code (p.q (p.stage b)) b :=
    ((Prod.Lex.lt_iff.mp h).resolve_left (not_lt.mpr (ha.trans hb.symm).ge)).2
  rwa [ha,hb] at hh

theorem missed (h : p.pos a < p.pos b) (ha : p.stage a = i)
    (hc : code (p.q i) b < code (p.q i) a) : b ∉ p.S i := by
  intro hb
  have := p.mono h
  have := p.first hb
  exact lt_asymm hc (p.sorted h ha (by omega))

theorem lower (x : ℤ) : {y | p.pos y < p.pos x}.Finite := by
  have h (n : ℕ) : {z | p.stage z ≤ n}.Finite := by
    induction n with
    | zero =>
      apply (p.finite 0).subset
      intro z hz
      have hh := p.here z
      rwa [Nat.eq_zero_of_le_zero hz] at hh
    | succ n ih =>
      apply (ih.union (p.finite (n+1))).subset
      intro z hz
      rcases lt_or_eq_of_le (show p.stage z ≤ n+1 from hz) with hlt | he
      · exact .inl (Nat.le_of_lt_succ hlt)
      · right
        exact he ▸ p.here z
  exact (h (p.stage x)).subset (fun _ hz => p.mono hz)

def Orders (f : ℕ ≃ ℤ) := ∀ a b, f.symm a < f.symm b → p.pos a < p.pos b

theorem enumerate : ∃ f : ℕ ≃ ℤ, p.Orders f := by
  obtain ⟨f,hf⟩ := enumerate_key p.pos p.inj p.lower
  exact ⟨f,fun a b h => by simpa using hf h⟩

end Deck
end Erdos195
