import Erdos195.KiteToll
import Erdos195.KiteAperture

/-! # A fixed multiplicative horizon for the entire aperture schedule -/

namespace Erdos195.Kite

open Erdos195.RayMerge Erdos195.Helm

def Light (g : ℕ → ℕ) := Summable fun n : ℕ => (g n:ℝ)/3^n

/-- A fixed (clock-dependent) multiplicative horizon, chosen *before*
the width schedule. The schedule need not be monotone. -/
def Bill (σ : ℤ) (A B : Ray) :=
  ∃ R : ℕ, 1 ≤ R ∧ ∀ g : ℕ → ℕ, (∀ n, g n ≤ 3^n) →
    Aperture σ A R g → Aperture σ B R g → Light g

variable {A B : Ray} {σ : ℤ}

theorem bill_of (a : Function.Injective A) (b : Function.Injective B) (s : Side σ)
    (x : Steady σ A) (y : Steady σ B)
    (u : Still σ (clock σ A)) (v : Still σ (clock σ B))
    (c : ∀ T, Coupled σ T (clock σ A) (clock σ B)) :
    Bill σ A B := by
  obtain ⟨L,h⟩ := install a s x u
  obtain ⟨M,w⟩ := install b s y v
  let T := max L M
  have p := h T (le_max_left _ _)
  have f := w T (le_max_right _ _)
  obtain ⟨t,j,k⟩ := p.seed
  obtain ⟨z,l,m⟩ := f.seed
  let S := max t z
  have r : 1 ≤ S := by have := p.tall;dsimp [S];omega
  refine ⟨(6*S+1).toNat,by omega,fun g G U V => ?_⟩
  have q : Ledger σ T S (clock σ A) (clock σ B) (fun n => g n) := by
    refine ⟨⟨t,⟨p,j⟩,k,le_max_left _ _⟩,⟨z,⟨f,l⟩,m,le_max_right _ _⟩,c T,?_,
      fun n => ⟨U.win s p.tall r n,V.win s p.tall r n⟩⟩
    exact fun n => ⟨by simp,by exact_mod_cast G n⟩
  simpa [Light] using q.sum

theorem internal_bill (a : Function.Injective A) (h : OneWay A)
    (x : Steady (-1) A) : Bill (-1) A A :=
  bill_of a a (Or.inl rfl) x x (internal_still a h) (internal_still a h)
    (fun _ => internal_lock h)

/-- No internal four-exclusion on either ray. -/
theorem mixed_bill (a : Function.Injective A) (b : Function.Injective B)
    (h : NoCross A B) (x : Steady 1 A) (y : Steady 1 B) : Bill 1 A B :=
  bill_of a b (Or.inr rfl) x y (mixed_still a b h) (mixed_still b a h.flip)
    (fun _ => mixed_lock h)

end Erdos195.Kite
