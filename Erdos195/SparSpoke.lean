import Erdos195.SparPair

/-! # A long mixed four if both opposite angular tests fail -/

namespace Erdos195.Spar
open Erdos195.Keel Erdos195.Mast Erdos195.Boom

/-- s=true reads increasing times; s=false reads decreasing times.
The index origin is shared and each ray uses positive distances. -/
def cmp (s : Bool) (A : ℕ → ℕ) (i j : ℕ) := Sign s (A i) (A j)

def Cone (K H : ℕ) (s : Bool) (A : ℕ → ℕ) :=
  ∃ x y : ℕ, Wide K x y ∧ y ≤ H ∧ Sign s (A y) (A x)

/-- A four from the tiny negative point −y through the positive
points x,2x+y,3x+2y, in the chosen temporal direction. -/
def Spoke (M H : ℕ) (s : Bool) (A B : ℕ → ℕ) :=
  ∃ x y : ℕ, 0 < y ∧ M*y ≤ x ∧ x+2*(x+y) ≤ H ∧
    Sign s (B y) (A x) ∧ Sign s (A x) (A (x+(x+y))) ∧
      Sign s (A (x+(x+y))) (A (x+2*(x+y)))

variable {A B : ℕ → ℕ} {s : Bool} {M H x y u v : ℕ}

theorem order (h : Function.Injective A) (s : Bool) : Track (cmp s A) := by
  unfold cmp
  cases s <;> simp only [Sign,Bool.false_eq_true,↓reduceIte]
  · exact ⟨fun a b => lt_trans b a,fun a b => lt_asymm b a,
      fun ne => lt_or_gt_of_ne (h.ne ne.symm)⟩
  exact ⟨fun a b => lt_trans a b,fun a b => lt_asymm a b,
    fun ne => lt_or_gt_of_ne (h.ne ne)⟩

theorem Spoke.of_nest (n : Nest M H (cmp s A) (cmp s B) x y u v) :
    Spoke M H s A B ∨ Spoke M H s B A := by
  have a := n.one
  have b := n.two
  have c : Sign s (B y) (A x) ∨ Sign s (A u) (B v) := by
    cases s <;> simp only [cmp,Sign,Bool.false_eq_true,↓reduceIte] at a b ⊢ <;> omega
  rcases c with e|e
  · exact Or.inl ⟨x,y,n.outer.pos,n.outer.wide,n.outer.cap,e,n.outer.fired⟩
  exact Or.inr ⟨v,u,n.inner.pos,n.inner.wide,n.inner.cap,e,n.inner.fired⟩

theorem spoke (K M : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ {A B : ℕ → ℕ}, Function.Injective A → Function.Injective B →
      ∀ s : Bool, Cone K H s A ∨ Cone K H s B ∨ Spoke M H s A B ∨ Spoke M H s B A := by
  obtain ⟨H,p,w⟩ := duel K M
  refine ⟨H,p,?_⟩
  intro A B ha hb s
  rcases w (order ha s) (order hb s) with a|b|⟨_,_,_,_,n⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  exact Or.inr (Or.inr (Spoke.of_nest n))

end Erdos195.Spar
