import Erdos195.SpanRay

/-! # The internal ray test at an arbitrary residue

The signs in the pullback account for the two different origins
of the positive and negative rays. The original times need not be
the times in the particular merge used to produce the witness.
-/

namespace Erdos195.Span
open Surge RayMerge

def Returns (A : Ray) (K : ℕ) (r d : ℤ) := ∀ a : ℕ → ℕ, Cheap a →
  ∀ (J N L : ℕ), 1 ≤ L → ∃ j x t : ℕ, J ≤ j ∧ d ∣ (x:ℤ)-r ∧ d*2^j ∣ (t:ℤ) ∧
    0 < t ∧ (L*2^(a j)*t)^(4*K) ≤ x^(2*K-1) ∧ N ≤ A (x+2*t) ∧
    A (x+2*t) < A (x+t) ∧ A (x+t) < A x

def Channel (A : Ray) (K : ℕ) (r : ℤ) := ∀ d : ℤ, 0 < d → Returns A K r d

variable {p : Ranking} {A : Ray} {K : ℕ} {s b r d : ℤ}

private theorem pull (ha : Function.Injective A) (hk : threshold ≤ K)
    (hs : s=1 ∨ s= -1) (hb : 0 ≤ b ∧ b ≤ 1) (hd : 0 < d)
    (ht : ∀ i j : ℕ, A i < A j ↔ p (s*(i+b)) < p (s*(j+b)))
    (f : Fires p K s r d) : Returns A K (s*r-b) d := by
  intro a h J N L hL
  obtain ⟨B,hB⟩ := Beacon.prior (clock_inj ha) (2*N)
  let F : ℤ := 2*L+B.toNat+3
  have hF : 1 ≤ F := by unfold F;omega
  obtain ⟨j,y,u,w⟩ := f _ h J 0 F hF
  let x := (s*y-b).toNat
  let t := (s*u).toNat
  have he : F ≤ s*y := by
    have hh := w.height (by unfold threshold at hk;omega) hF
    exact (le_mul_of_one_le_right (by omega) (Branch.Grid.step (k := a j))).trans
      ((le_mul_of_one_le_right (by positivity) (show 1 ≤ d*2^j from
        mul_pos hd (by positivity))).trans hh)
  have hx : (x:ℤ)=s*y-b := by unfold x;omega
  have hu : (t:ℤ)=s*u := Int.toNat_of_nonneg w.forward.le
  have hx' : s*((x:ℤ)+b)=y := by rw [hx,sub_add_cancel];rcases hs with rfl|rfl <;> ring
  have hu' : s*(t:ℤ)=u := by rw [hu];rcases hs with rfl|rfl <;> ring
  have hw : Short K x ((L:ℤ)*2^(a j)*t) := by
    apply Short.half _ w.dist.le (by unfold F at he;omega)
    apply w.cost.weaken (by positivity) _ w.dist.le le_rfl
    rw [←hu,mul_assoc F,mul_assoc (L:ℤ),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold F;omega) (by positivity)
  have hn := hB (x+2*t : ℕ) (by unfold F at he;omega)
  rw [clock_eq] at hn
  refine ⟨j,x,t,w.mesh,?_,by rw [hu];exact dvd_mul_of_dvd_right w.stride _,
    by have := w.forward;omega,?_,by omega,?_⟩
  · rw [hx,show s*y-b-(s*r-b)=s*(y-r) by ring]
    exact dvd_mul_of_dvd_right w.base _
  · unfold Short at hw
    exact_mod_cast hw
  · rw [ht,ht,show s*((↑(x+2*t:ℕ):ℤ)+b)=y+2*u by
      push_cast;linear_combination hx'+2*hu',show s*((↑(x+t:ℕ):ℤ)+b)=y+u by
      push_cast;linear_combination hx'+hu',hx']
    exact w.back

theorem east (ha : Function.Injective A) (hk : threshold ≤ K)
    (ht : Same A (right p)) (f : AllAt p K 1 r) : Channel A K r := by
  intro d hd
  simpa only [one_mul,sub_zero] using pull ha hk (.inl rfl) (b := 0) (by decide)
    hd (fun i j => by simpa only [right,add_zero,one_mul] using ht i j) (f d hd)

theorem west (ha : Function.Injective A) (hk : threshold ≤ K)
    (ht : Same A (left p)) (f : AllAt p K (-1) r) : Channel A K (-1-r) := by
  intro d hd
  have he := pull ha hk (.inr rfl) (b := 1) (by decide) hd
    (fun i j => by rw [ht];unfold left;rw [show -1*((i:ℤ)+1)= -1-i by ring,
      show -1*((j:ℤ)+1)= -1-j by ring]) (f d hd)
  rwa [show (-1:ℤ)*r-1= -1-r by ring] at he

end Erdos195.Span
