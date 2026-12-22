import Erdos195.BranchShot

/-!
# A single direction for all grids at an anchor

At fixed modulus the coefficient is absolute after scaling by the
modulus. Allowing a coefficient chosen for each modulus gives a common sign.
-/

namespace Erdos195.Branch
open Surge Tide

variable {p : Ranking} {r b d e s x t C : ℤ} {a f : ℕ → ℕ} {J B n j I A m : ℕ}

theorem Shot.weaken (h : Shot p s r d C a J B n j x t) (hd : e ∣ d)
    (ha : ∀ i, f i ≤ a i) (hi : I ≤ J) (hb : A ≤ B) (hm : m ≤ n) :
    Shot p s r e C f I A m j x t :=
  ⟨hi.trans h.mesh,hd.trans h.base,(mul_dvd_mul_right hd _).trans h.stride,
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hb : (A:ℤ) ≤ B) (by positivity)).trans h.large,
    (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (ha _)).trans h.price,h.cost,h.forward,
    hm.trans h.late,h.back⟩

def Fires (p : Ranking) (s r d C : ℤ) := ∀ a : ℕ → ℕ, Cheap a → ∀ J B n : ℕ,
  ∃ (j : ℕ) (x t : ℤ), Shot p s r d C a J B n j x t

theorem side (hp : Function.Injective p) (h4 : FourFree p) (r d : ℤ) (hd : 0 < d) :
    Fires p 1 r d (2*10^21*d) ∨ Fires p (-1) r d (2*10^21*d) := by
  by_contra! h
  unfold Fires at h
  push Not at h
  obtain ⟨⟨a,ha,J,B,n,hp'⟩,⟨f,hf,I,A,m,hn⟩⟩ := h
  obtain ⟨s,j,x,t,hs,h⟩ :=
    lattice hp h4 r d hd (cheap_add ha hf) (max J I) (max B A) (max n m)
  rcases hs with rfl|rfl
  · exact hp' j x t (h.weaken (dvd_refl _) (by intro;omega) (by omega) (by omega) (by omega))
  · exact hn j x t (h.weaken (dvd_refl _) (by intro;omega) (by omega) (by omega) (by omega))

def AllAt (p : Ranking) (s r : ℤ) := ∀ d : ℤ, 0 < d → ∃ K : ℤ, 0 < K ∧ Fires p s r d K

/-- One direction, every summable price, every modulus and every late cut. -/
theorem ray (hp : Function.Injective p) (h4 : FourFree p) (r : ℤ) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ AllAt p s r := by
  by_cases h : ∀ e : ℤ, 0 < e → ∃ K : ℤ, 0 < K ∧ Fires p 1 r e K
  · exact ⟨1,.inl rfl,h⟩
  push Not at h
  obtain ⟨d,hd,h⟩ := h
  refine ⟨-1,.inr rfl,fun e he => ?_⟩
  let K := 2*10^21*(d*e)
  have hk : 0 < K := by unfold K;positivity
  rcases side hp h4 r (d*e) (mul_pos hd he) with h'|h'
  · apply False.elim
    apply h K hk
    intro a ha J B n
    obtain ⟨j,x,t,w⟩ := h' _ ha J B n
    exact ⟨j,x,t,w.weaken (dvd_mul_right _ _) (fun _ => le_rfl) le_rfl le_rfl le_rfl⟩
  · refine ⟨K,hk,fun a ha J B n => ?_⟩
    obtain ⟨j,x,t,w⟩ := h' _ ha J B n
    exact ⟨j,x,t,w.weaken (dvd_mul_left _ _) (fun _ => le_rfl) le_rfl le_rfl le_rfl⟩

end Erdos195.Branch
