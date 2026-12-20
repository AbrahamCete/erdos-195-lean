import Erdos195.LaneWall

/-!
# An ordinary point cannot absorb all the linear contacts

An anchored minimum exists because the ranks are natural numbers.
Two successive even phases would put an earlier lifted odd column
before that minimum. This step uses a least rank, not just a finite
or bi-infinite linear order.
-/

namespace Erdos195.Lane

open Escape Inward

variable {p : Ranking}

theorem nest (p : Ranking) (k j : ℕ) :
    zoom (zoom p k 0) j 0 = zoom p (k+j) 0 := by
  funext x
  simp [zoom,pow_add,mul_assoc]

private theorem pair (p : Ranking) :
    ∃ k : ℕ, ∃ b : ℤ, 15 ≤ b ∧ b%2 = 1 ∧ ∀ j : ℕ, ∀ a : ℤ, 15 ≤ a → a%2 = 1 →
      coarse (zoom p k 0) b ≤ coarse (zoom p j 0) a := by
  classical
  have he : ∃ n : ℕ, ∃ k : ℕ, ∃ b : ℤ, 15 ≤ b ∧ b%2 = 1 ∧ coarse (zoom p k 0) b = n :=
    ⟨_,0,15,le_rfl,by decide,rfl⟩
  obtain ⟨k,b,hb,ho,hr⟩ := Nat.find_spec he
  refine ⟨k,b,hb,ho,fun j a ha ha' => ?_⟩
  rw [hr]
  exact Nat.find_min' he ⟨j,a,ha,ha',rfl⟩

theorem Anchor.escape (h : Anchor p) : ∃ k : ℕ, Phase (zoom p k 0) 1 := by
  by_contra! hno
  have even (k : ℕ) : Phase (zoom p k 0) 0 := by
    obtain ⟨j,hj⟩ := (h.lift k).road.settle
    have := hj.bit
    by_cases h₁ : j = 1
    · subst j; exact (hno k hj).elim
    rwa [show j = 0 by omega] at hj
  obtain ⟨k,b,hb,ho,he⟩ := pair p
  have hh := h.lift k
  apply hh.block (even k) (by rw [nest]; exact even _) hb ho
  intro i hi hr
  have hn : coarse (zoom p k 0) b ≠ coarse (zoom p k 0) i :=
    fun e => hi (mul_left_cancel₀ (by decide : mesh ≠ 0) (hh.inj e)).symm
  refine lt_of_le_of_ne ?_ hn
  rcases hr with ⟨hw,hm⟩ | ⟨hw,hm⟩
  · exact he k i hw hm
  have hg := he (k+1) (i/2) (by omega) (by omega)
  rw [← nest] at hg
  rw [show coarse (zoom (zoom p k 0) 1 0) (i/2) = coarse (zoom p k 0) i by
    unfold coarse
    simp only [zoom,pow_one,add_zero]
    rw [mul_left_comm 2 mesh,show 2*(i/2) = i by omega]] at hg
  exact hg

/-- Linear budgets eventually miss the cylinder of zero at a fixed
precision, independently of the size of the budget. -/
theorem Anchor.misses (h : Anchor p) :
    ∃ k : ℕ, ∀ D : ℕ, ∃ T : ℤ, ∀ x : ℤ, T ≤ x → D*x < (p (2^k*x):ℤ) := by
  obtain ⟨k,he⟩ := h.escape
  refine ⟨k+1,fun D => ?_⟩
  obtain ⟨T,ht⟩ := he.delay (h.lift k).road D
  refine ⟨max 1 T,fun x hx => ?_⟩
  have hh := ht (2*x) (by omega) (by omega)
  rw [zoom,add_zero,← mul_assoc (2^k : ℤ),← pow_succ] at hh
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by omega) (by positivity)) hh

/-- No regularity is assumed of the ranking away from the single
ordinary 2-adic point zero. Each precision has its own budget. -/
def Visits (p : Ranking) : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, ∀ T : ℤ, ∃ x : ℤ, T ≤ x ∧ (p (2^k*x):ℤ) ≤ D*x

theorem Visits.lift (h : Visits p) (j : ℕ) : Visits (zoom p j 0) := by
  intro k
  simpa only [zoom,pow_add,mul_assoc,add_zero] using h (j+k)

theorem Anchor.not_visits (h : Anchor p) (hv : Visits p) : False := by
  obtain ⟨k,hk⟩ := h.misses
  obtain ⟨D,hD⟩ := hv k
  obtain ⟨T,ht⟩ := hk D
  obtain ⟨x,hx,hp⟩ := hD T
  exact not_lt_of_ge hp (ht x hx)

theorem Visits.fixed (hv : Visits p) (hp : Function.Injective p) (hu : Up p) :
    ∃ z : ℤ, 0 < z ∧ z ≤ 2^59 ∧ z%2 = 1 ∧
    ∀ B n m : ℕ, ∃ (x : ℤ) (k : ℕ), (B:ℤ) < x ∧ m ≤ k ∧ 2^m ∣ x ∧
      let t := 2^k*z
      t ≤ 2*x ∧ n ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  let P (z : ℤ) (i : ℕ) := 0 < z ∧ ∃ (x : ℤ) (k : ℕ), (i:ℤ) < x ∧ i ≤ k ∧
    2^i ∣ x ∧ let t := 2^k*z
    t ≤ 2*x ∧ i ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x
  have hw (i : ℕ) : ∃ z : ℤ, |z| ≤ 2^59 ∧ z%2 = 1 ∧ P z i := by
    obtain ⟨L,hL⟩ := radius hp (p 0+1+i)
    let j := i+L+1
    have hh : (j:ℤ) < 2^j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
    have hd : (0:ℤ) < 2^j := by positivity
    have hl (x : ℤ) (hx : 0 < x) : max (i:ℤ) L < 2^j*x := by
      exact lt_of_lt_of_le (b := (2:ℤ)^j) (by unfold j at *; omega)
        (le_mul_of_one_le_right hd.le (by omega))
    have hg : ¬ Still (zoom p j 0) := by
      intro hs
      refine Anchor.not_visits ⟨zoom_inj hp _ _,hu.zoom j le_rfl,hs,?_⟩ (hv.lift j)
      intro x hx
      simp only [zoom,mul_zero,add_zero]
      have := hl x hx
      have := hL (2^j*x) (by omega)
      omega
    unfold Still at hg
    push Not at hg
    obtain ⟨x,t,hx,ht,he,hs,h₁,h₂,_⟩ := hg
    obtain ⟨z,hz,ho,k,rfl⟩ := hs.odd ht.ne'
    have hz' : 0 < z := pos_of_mul_pos_right ht (by positivity)
    have hq := hl x (by omega)
    have hij : i ≤ j := by unfold j; omega
    refine ⟨z,hz,ho,hz',2^j*x,j+k,by omega,by omega,
      dvd_trans (pow_dvd_pow _ hij) (dvd_mul_right _ _),?_⟩
    dsimp only
    rw [show (2:ℤ)^(j+k)*z = 2^j*(2^k*z) by rw [pow_add,mul_assoc],
        show (2:ℤ)^j*x+2*(2^j*(2^k*z)) = 2^j*(x+2*(2^k*z)) by ring,
        ← mul_add]
    simp only [zoom,add_zero] at h₁ h₂
    have hk := hl (x+2*(2^k*z)) (by omega)
    have hw := hL (2^j*(x+2*(2^k*z))) (by omega)
    refine ⟨?_,by omega,h₁,h₂⟩
    rw [mul_left_comm 2 (2^j : ℤ)]
    exact mul_le_mul_of_nonneg_left (by omega) hd.le
  obtain ⟨z,hz,ho,hr⟩ := recur hw
  obtain ⟨_,_,hz',_⟩ := hr 0
  refine ⟨z,hz',(le_abs_self z).trans hz,ho,fun B n m => ?_⟩
  obtain ⟨i,hi,_,x,k,hx,hk,hm,hu,hn,h₁,h₂⟩ := hr (max B (max n m))
  exact ⟨x,k,by omega,by omega,dvd_trans (pow_dvd_pow _ (by omega : m ≤ i)) hm,
    hu,by omega,h₁,h₂⟩

end Erdos195.Lane
