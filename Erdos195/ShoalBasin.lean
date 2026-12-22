import Erdos195.ShoalFilter
import Erdos195.ShoalTags
import Erdos195.RillMass

/-! # A comparison service with a list of exceptional columns -/

namespace Erdos195.Shoal
open Rill Flare Tide

def fan : ℕ := 2^33

/-- At each valuation one tag can stand for an arbitrary set of starts
in the same class. The coefficient z need not be odd at this stage. -/
structure Basin (p : Ranking) (B : Tags) (O Z : ℤ) (n h : ℕ) : Prop where
  inj : Function.Injective p
  free : FourFree p
  big : 10^6 ≤ Z
  pay : fan * price Z ≤ (2:ℤ)^h
  record : ∀ a z : ℤ, ∀ i : ℕ, O-2^(n+h) ≤ a → 0 < z → z ≤ 2^h → i ≤ n+h →
    Desc p a (z*2^i) → ∃ b ∈ B i, 2^i ∣ a-b

variable {p : Ranking} {B : Tags} {O Z s f r : ℤ} {n h i l : ℕ}

private theorem Basin.clean (w : Basin p B O Z n h) (hs : O ≤ s)
    (hf : 0 < f) (hf' : f ≤ fan) (he : i+l=n) (hr : 0 ≤ r)
    (hc : ∀ x ∈ marks B s f (n+h), ¬ (2:ℤ)^i ∣ x-r) :
    Well (lane p (s+f*r) (f*2^i)) 0 Z (2^l) := by
  refine ⟨laneInj w.inj _ (by positivity),laneFree w.free _ _,w.big,
    one_le_pow₀ (by decide),?_⟩
  intro a t ha ht hw hh hd
  obtain ⟨z,j,hz,hz',eq⟩ := hh
  have hp := w.pay
  have h₀ : f*price Z ≤ 2^h :=
    (mul_le_mul_of_nonneg_right hf' (by omega : 0 ≤ price Z)).trans hp
  have h₁ : price Z ≤ 2^h := (le_mul_of_one_le_left (by omega) (show 1 ≤ f from hf)).trans h₀
  have hi : j ≤ h+l := by
    have hg : (2:ℤ)^j ≤ 2^(h+l) := calc
      _ ≤ z*2^j := le_mul_of_one_le_left (by positivity) (show 1 ≤ z from hz)
      _ = t := eq.symm
      _ ≤ _ := by rw [pow_add];exact hw.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
    exact (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp hg
  have hl : O-2^(n+h) ≤ s+f*r+f*2^i*a := by
    rw [←he,pow_add,pow_add]
    linarith [mul_nonneg hf.le hr,mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ f*2^i),
      mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ (2:ℤ)^i*2^l)]
  have he' : Desc p (s+f*r+f*2^i*a) (f*z*2^(i+j)) := by
    unfold Desc lane at hd
    rw [eq] at hd
    unfold Desc;rw [pow_add]
    ring_nf at hd ⊢
    exact hd
  obtain ⟨b,hb,hb'⟩ := w.record _ _ _ hl (mul_pos hf hz)
    ((mul_le_mul_of_nonneg_left hz' hf.le).trans h₀) (by omega) he'
  obtain ⟨x,hx,hx'⟩ := marked hf (by omega : i ≤ i+j) (by omega : i+j ≤ n+h) hb hb'
  exact hc x hx hx'

theorem Basin.screen {A : ℤ → Prop} {J R : ℕ} (w : Basin p B O Z n h)
    (hs : O ≤ s) (hf : 0 < f) (hf' : f ≤ fan) (hc : 100*(2^J+18) ≤ Z)
    (hb : (J+1)^2 ≤ R) (g : Gain (Earlier (lane p s f)) (2^n) A) :
    Screen A (marks B s f (n+h)) J R n := by
  intro i k he r hr hr' hd
  have v := w.clean hs hf hf' he hr hd
  have u := v.panels (a := 0) le_rfl (f := 1) (by decide) (by decide)
    (n := J*k) le_rfl hc
  rw [←he,pow_add] at g
  have hh := g.sub hr hr'
  have eq : Rill.Sub (Earlier (lane p s f)) r (2^i) =
      Earlier (lane (lane p (s+f*r) (f*2^i)) 0 1) := by
    funext x y;simp only [Rill.Sub,Earlier,lane];ring_nf
  rw [eq] at hh
  exact hh.batches u hb


theorem Basin.restrict (w : Basin p B O Z n h) (hi : i ≤ n) : Basin p B O Z i h := by
  refine ⟨w.inj,w.free,w.big,w.pay,?_⟩
  intro a z j ha hz ht hj
  have he : (2:ℤ)^(i+h) ≤ 2^(n+h) := pow_le_pow_right₀ (by decide) (by omega)
  exact w.record _ _ _ (by omega) hz ht (by omega)

/-- Read the bottom n−u batches freely; on any tag-free subrow
the last u batches cost only R^u. -/
theorem Basin.step {J Q R u : ℕ} (w : Basin p B O Z (J*n) h)
    (hs : O ≤ s) (hf : 0 < f) (hf' : f ≤ fan)
    (hc : 100*(2^J+18) ≤ Z) (hw : Q=2^J)
    (hb : (J+1)^2 ≤ R) (hr : 2 ≤ R) (hu : u ≤ n) (T : ℕ) :
    Step (lane p s f) T (Q^n) (R^u*(Q^(n-u)+Q*fan*volume B (J*n+h))) := by
  subst Q
  rw [←pow_mul,←pow_mul]
  intro a
  apply step_of_cover
  let A := fun i : ℤ => 0 ≤ i ∧ i < 2^(J*n) ∧
    T ≤ lane p s f (a+i) ∧ lane p s f (a+2^(J*n)+i) < T
  have hit : Gain (Earlier (lane p (s+f*a) f)) (2^(J*n)) A := by
    refine ⟨fun h => ⟨h.1,h.2.1⟩,?_⟩
    intro x y hx hy he
    have hl := hx.2.2.1
    have hh := hy.2.2.2
    simp only [Earlier,lane] at he hl hh
    rw [show s+f*a+f*x=s+f*(a+x) by ring,
        show s+f*a+f*(2^(J*n)+y)=s+f*(a+2^(J*n)+y) by ring] at he
    omega
  have v := w.screen (hs.trans (le_add_of_nonneg_right (by positivity))) hf hf' hc hb hit
  have he : J*(n-u)+J*u=J*n := by rw [←Nat.left_distrib,Nat.sub_add_cancel hu]
  have z := Screen.loss (i := J*(n-u)) (k := u) hr
    (show Screen A (marks B (s+f*a) f (J*n+h)) J R (J*(n-u)+J*u) by rw [he];exact v)
  rw [he] at z
  apply z.mono
  rw [mul_assoc (2^J)]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
    ((marks_size hf).trans (Nat.mul_le_mul_right _ (by omega)))) _)

end Erdos195.Shoal
