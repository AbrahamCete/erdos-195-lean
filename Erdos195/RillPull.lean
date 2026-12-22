import Erdos195.RillRay
import Erdos195.SpanPull

/-! # The finite-alphabet test in the original ray orders -/

namespace Erdos195.Rill
open Surge RayMerge

/-- All times are original times. No reference to a merge or priority
rule occurs in the test. The step is positive and has fixed relative
odd part z throughout the test. -/
def Returns (A : Ray) (K : ℕ) (r d z : ℤ) := ∀ a : ℕ → ℕ, Cheap a →
  ∀ (J N L : ℕ), 1 ≤ L → ∃ j k x t : ℕ, J ≤ j ∧ j ≤ k ∧ d*2^J ∣ (x:ℤ)-r ∧
    (t:ℤ) = d*2^k*z ∧ 0 < t ∧ (L*2^(a j)*t)^(2*K) ≤ x^(K+1) ∧ N ≤ A (x+2*t) ∧
    A (x+2*t) < A (x+t) ∧ A (x+t) < A x

def Channel (A : Ray) (r : ℤ) := ∀ K : ℕ, 0 < K → ∀ d : ℤ, 0 < d →
  ∃ z : ℤ, z%2 = 1 ∧ 0 < z ∧ Returns A K r d z

variable {p : Ranking} {A : Ray} {K : ℕ} {s b r d z : ℤ}

private theorem pull (ha : Function.Injective A) (hk : 0 < K)
    (hs : s=1 ∨ s= -1) (hb : 0 ≤ b ∧ b ≤ 1) (hd : 0 < d) (hz : 0 < s*z)
    (ht : ∀ i j : ℕ, A i < A j ↔ p (s*(i+b)) < p (s*(j+b)))
    (f : Fires p K r d z) : Returns A K (s*r-b) d (s*z) := by
  intro a h J N L hL
  obtain ⟨B,hB⟩ := Beacon.prior (clock_inj ha) (2*N)
  let F : ℤ := 2*L+B.toNat+3
  have hF : 1 ≤ F := by unfold F;omega
  obtain ⟨j,k,y,w⟩ := f _ h J 0 F hF
  let u := d*2^k*z
  let x := (s*y-b).toNat
  let t := (s*u).toNat
  have hy : 0 < s*y := by
    rcases mul_pos_iff.mp w.side with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      rcases hs with rfl|rfl <;> omega
  have hy' : |y| = s*y := by rcases hs with rfl|rfl <;> rw [abs_eq_max_neg] <;> omega
  have hg : s*u = d*2^k*(s*z) := by unfold u;ring
  have hp : 0 < s*u := by rw [hg];exact mul_pos (by positivity) hz
  have hp' : |u| = s*u := by rcases hs with rfl|rfl <;> rw [abs_eq_max_neg] <;> omega
  have he : F ≤ s*y := by
    rw [←hy']
    exact (le_mul_of_one_le_right (by omega) (Branch.Grid.step (k := a j))).trans
      ((le_mul_of_one_le_right (by positivity) (show 1 ≤ d*2^k from
        mul_pos hd (by positivity))).trans (w.height hk hd hF))
  have hx : (x:ℤ)=s*y-b := by unfold x;omega
  have hu : (t:ℤ)=s*u := Int.toNat_of_nonneg hp.le
  have hx' : s*((x:ℤ)+b)=y := by rw [hx,sub_add_cancel];rcases hs with rfl|rfl <;> ring
  have hu' : s*(t:ℤ)=u := by rw [hu];rcases hs with rfl|rfl <;> ring
  have hw : Narrow K x ((L:ℤ)*2^(a j)*t) := by
    apply Narrow.half _ hk (abs_nonneg y) (by unfold F at he;omega)
    apply w.cost.weaken (by positivity) _ (abs_nonneg y) le_rfl
    change 2*((L:ℤ)*2^(a j)*t) ≤ F*2^(a j)*|u|
    rw [hp',←hu,mul_assoc F,mul_assoc (L:ℤ),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold F;omega) (by positivity)
  have hn := hB (x+2*t : ℕ) (by unfold F at he;omega)
  rw [clock_eq] at hn
  refine ⟨j,k,x,t,w.mesh,w.level,?_,hu.trans hg,by omega,?_,by omega,?_⟩
  · rw [hx,show s*y-b-(s*r-b)=s*(y-r) by ring]
    exact dvd_mul_of_dvd_right w.base _
  · unfold Narrow at hw
    exact_mod_cast hw
  · rw [ht,ht,show s*((↑(x+2*t:ℕ):ℤ)+b)=y+2*u by
      push_cast;linear_combination hx'+2*hu',show s*((↑(x+t:ℕ):ℤ)+b)=y+u by
      push_cast;linear_combination hx'+hu',hx']
    exact w.back

theorem east (ha : Function.Injective A) (hk : 0 < K) (hd : 0 < d) (hz : 0 < z)
    (ht : Same A (right p)) (f : Fires p K r d z) : Returns A K r d z := by
  simpa only [one_mul,sub_zero] using pull ha hk (.inl rfl) (b := 0) (by decide)
    hd (by simpa only [one_mul] using hz : 0 < 1*z)
    (fun i j => by simpa only [right,add_zero,one_mul] using ht i j) f

theorem west (ha : Function.Injective A) (hk : 0 < K) (hd : 0 < d) (hz : z < 0)
    (ht : Same A (left p)) (f : Fires p K r d z) : Returns A K (-1-r) d (-z) := by
  have he := pull ha hk (.inr rfl) (b := 1) (by decide) hd (by omega : 0 < -1*z)
    (fun i j => by rw [ht];unfold left;rw [show -1*((i:ℤ)+1)= -1-i by ring,
      show -1*((j:ℤ)+1)= -1-j by ring]) f
  rwa [show (-1:ℤ)*r-1= -1-r by ring,neg_one_mul] at he

end Erdos195.Rill
