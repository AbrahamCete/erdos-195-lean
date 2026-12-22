import Erdos195.ShoalMany
import Erdos195.RillPull

/-! # Pulling the divergent test back to the original ray orders

On either ray the factor in a pulled-back test is positive. Thus the
start x is strictly positive and the clock is just twice the original
time at all three sites. No comparisons made by a merge are retained.
-/

namespace Erdos195.Shoal
open Surge RayMerge Tide

variable {V Γ : ℕ → ℕ} {p : Ranking} {A : Ray} {s b r d z : ℤ}

theorem wake_clock {L N j : ℕ} {B y : ℤ} (hv : Gentle V)
    (hs : s=1 ∨ s= -1) (hb : 0 ≤ b ∧ b ≤ 1) (hd : 0 < d) (hz : 0 < s*z)
    (ht : ∀ i j : ℕ, A i < A j ↔ p (s*(i+b)) < p (s*(j+b)))
    (hB : ∀ b, B ≤ b → N ≤ clock A b)
    (w : wakes p V r d z (L+B.toNat+2) 0 j y) :
    wakes (clock A) V (s*r-b) d (s*z) L N j (s*y) := by
  let a := r+d*y
  let u := d*(z*2^j)
  let x := s*a-b
  let t := s*u
  have he : s*r-b+d*(s*y) = x := by unfold x a;ring
  have hh : d*(s*z*2^j) = t := by unfold t u;ring
  have ha' : 0 < s*a := by
    rcases mul_pos_iff.mp (show 0 < a*z from w.1) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      rcases hs with rfl|rfl <;> omega
  have ht' : 0 < t := by rw [←hh];positivity
  have h₁ : |a|=s*a := by rcases hs with rfl|rfl <;> rw [abs_eq_max_neg] <;> omega
  have h₂ : |u|=t := by unfold t at *;rcases hs with rfl|rfl <;> rw [abs_eq_max_neg] <;> omega
  have hc : ((L+B.toNat+2:ℕ):ℤ)*V j*|u| ≤ |a| := w.2.1
  rw [h₁,h₂] at hc
  push_cast at hc
  have hg : (1:ℤ) ≤ (V j:ℤ)*t :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hv.1 j) ht'
  have hu : (L:ℤ)*V j*t+B.toNat+2 ≤ s*a := by
    linarith [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (B.toNat:ℤ)+2)]
  have hw : 0 ≤ (L:ℤ)*V j*t := by positivity
  have hx : 0 < x := by unfold x;omega
  have h₃ : s*(x+b)=a := by unfold x;rw [sub_add_cancel];rcases hs with rfl|rfl <;> ring
  have h₄ : s*t=u := by unfold t;rcases hs with rfl|rfl <;> ring
  have lift (i k : ℤ) (hi : 0 ≤ i) (hk : 0 ≤ k) :
      clock A i < clock A k ↔ p (s*(i+b)) < p (s*(k+b)) := by
    have hu := ht i.toNat k.toNat
    rw [Int.toNat_of_nonneg hi,Int.toNat_of_nonneg hk] at hu
    simp only [clock,ite_eq_left hi,ite_eq_left hk]
    omega
  unfold wakes;dsimp only
  rw [he,hh]
  refine ⟨mul_pos hx hz,?_,hB _ (by unfold x;omega),?_⟩
  · rw [abs_of_pos hx,abs_of_pos ht']
    unfold x;omega
  unfold Desc
  rw [lift _ _ (by omega) (by omega),lift _ _ (by omega) (by omega),
    show s*(x+2*t+b)=a+2*u by linear_combination h₃+2*h₄,
    show s*(x+t+b)=a+u by linear_combination h₃+h₄,h₃]
  exact w.2.2.2

private theorem pull_clock (ha : Function.Injective A) (hv : Gentle V)
    (hs : s=1 ∨ s= -1) (hb : 0 ≤ b ∧ b ≤ 1) (hd : 0 < d) (hz : 0 < s*z)
    (ht : ∀ i j : ℕ, A i < A j ↔ p (s*(i+b)) < p (s*(j+b)))
    (f : Fleet p Γ V r d z) : Fleet (clock A) Γ V (s*r-b) d (s*z) := by
  intro L N
  obtain ⟨B,hB⟩ := Beacon.prior (clock_inj ha) N
  apply (f (L+B.toNat+2) 0).lift (m := 0) (fun _ => le_rfl)
  intro j
  apply sites_map (fun y => s*y)
  · intro y y' he
    rcases hs with rfl|rfl
    · simpa only [one_mul,Nat.add_zero] using he
    rw [show -1*y- -1*y'= -(y-y') by ring] at he
    exact dvd_neg.mp he
  intro y w
  exact wake_clock hv hs hb hd hz ht hB w

theorem Fleet.east (f : Fleet p Γ V r d z) (ha : Function.Injective A)
    (hv : Gentle V) (hd : 0 < d) (hz : 0 < z) (ht : Same A (right p)) :
    Fleet (clock A) Γ V r d z := by
  simpa only [one_mul,sub_zero] using pull_clock ha hv (.inl rfl) (b := 0) (by decide)
    hd (by simpa only [one_mul] using hz : 0 < 1*z)
    (fun i j => by simpa only [right,add_zero,one_mul] using ht i j) f

theorem Fleet.west (f : Fleet p Γ V r d z) (ha : Function.Injective A)
    (hv : Gentle V) (hd : 0 < d) (hz : z < 0) (ht : Same A (left p)) :
    Fleet (clock A) Γ V (-1-r) d (-z) := by
  have hh := pull_clock ha hv (.inr rfl) (b := 1) (by decide) hd (by omega : 0 < -1*z)
    (fun i j => by rw [ht];unfold left;rw [show -1*((i:ℤ)+1)= -1-i by ring,
      show -1*((j:ℤ)+1)= -1-j by ring]) f
  rwa [show (-1:ℤ)*r-1= -1-r by ring,neg_one_mul] at hh

end Erdos195.Shoal
