import Erdos195.WakeScan

/-!
# Large packets or simultaneous escape on a finite list of rays

The window of exponents can be shared by all clocks on the list.
The same is true of its full length, not just of one chosen point.
-/

namespace Erdos195.Wake
open Tide Finset

def Rich (p : Ranking) := ∀ M A : ℕ, ∃ j : ℕ, ∃ r : ℤ, ∃ E : Finset ℤ,
  M < E.card ∧ (∀ x ∈ E, (A:ℤ) ≤ x ∧ x%(2^j) = r) ∧ Mono p (2^j) E ∧ DisjointAt (2^j) E

def Quiet (P : Finset Ranking) := ∀ b : ℕ, ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ J ≥ L,
  ∀ p ∈ P, ∀ k : ℕ, tower J 0 ≤ k → k < tower J 1 → early p k (k^(2^b:ℕ)) < ε

variable {p : Ranking} {P : Finset Ranking}

theorem early_nonneg (p : Ranking) (k u : ℕ) : 0 ≤ early p k u := by
  unfold early Outward.density; positivity

theorem calm (hp : Function.Injective p) (h : RayFree p) (hr : ¬ Rich p) :
    ∃ B A : ℕ, ∀ s ≥ A, energy p s ≤ ceiling B := by
  unfold Rich at hr
  push Not at hr
  obtain ⟨M,A,hM⟩ := hr
  refine ⟨2*M,A+1,?_⟩
  intro s hs
  obtain ⟨j,_,r,E,he,hm,hd,hc⟩ := line hp h (by omega : 0 < s)
  have hl : E.card ≤ M := by
    by_contra! hh
    refine hM j r E hh ?_ hm hd
    intro x hx
    obtain ⟨he,k,hk,hx',_⟩ := he x hx
    have := (mem_Ico.mp hk).1
    have h₀ : A ≤ 2^k := by have := Nat.lt_two_pow_self (n := k); omega
    exact ⟨le_trans (by exact_mod_cast h₀) hx',he⟩
  apply hc.trans
  unfold ceiling
  gcongr

theorem common (P : Finset Ranking)
    (h : ∀ p ∈ P, ∃ B A : ℕ, ∀ s ≥ A, energy p s ≤ ceiling B) :
    ∃ B A : ℕ, ∀ p ∈ P, ∀ s ≥ A, energy p s ≤ ceiling B := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert p P hmem ih =>
    obtain ⟨b,a,hp⟩ := h p (mem_insert_self _ _)
    obtain ⟨B,A,hP⟩ := ih (fun q hq => h q (mem_insert_of_mem hq))
    refine ⟨B+b,A+a,?_⟩
    intro q hq s hs
    rcases mem_insert.mp hq with rfl|hq
    · apply (hp s (by omega)).trans
      unfold ceiling; gcongr; omega
    · apply (hP q hq s (by omega)).trans
      unfold ceiling; gcongr; omega

private theorem tower_room (N b J : ℕ) (hj : N+b+12 ≤ J) :
    let s := 2^(J+N+b+2)
    s+s+18 ≤ 2^(2^J:ℕ) := by
  have two (m : ℕ) (hm : 1 ≤ m) : 2*m ≤ 2^m := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    induction k with
    | zero => decide
    | succ k ih =>
      rw [← Nat.add_assoc,pow_succ]
      omega
  have e : J+N+b+2+2 ≤ 2^J := by have := two J (by omega); omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) e
  have := Nat.lt_two_pow_self (n := J+N+b+2)
  rw [pow_add _ (J+N+b+2) 2] at h
  dsimp; omega

private theorem fleet (P : Finset Ranking)
    (h : ∀ p ∈ P, Function.Injective p ∧ RayFree p)
    (hs : ∃ B A : ℕ, ∀ p ∈ P, ∀ s ≥ A, energy p s ≤ ceiling B) : Quiet P := by
  obtain ⟨B,A,hs⟩ := hs
  intro b ε he L
  by_contra! hbad
  choose q hq k hlo hhi hx using hbad
  let C := 1 + ((b+2:ℕ):ℝ)*ceiling B
  obtain ⟨N,hN⟩ := exists_nat_gt ((P.card:ℝ)*C/ε)
  rw [div_lt_iff₀ he] at hN
  let J := N+b+12+L+A
  let s := 2^(J+N+b+2)
  have ha : A ≤ s := by
    have := Nat.lt_two_pow_self (n := J+N+b+2)
    unfold s; unfold J at *; omega
  have hj (i : ℕ) : J+i ≥ L := by unfold J; omega
  let w (i : ℕ) := k (J+i) (hj i)
  have hw : Slice (tower J) w N := by
    intro i _
    have hl := hlo (J+i) (hj i)
    have hu := hhi (J+i) (hj i)
    simp only [tower,add_zero,← Nat.add_assoc] at hl hu ⊢
    exact ⟨hl,hu⟩
  let f (i : ℕ) (p : Ranking) := early p (w i) ((w i)^(2^b:ℕ))
  have small (p : Ranking) (hp : p ∈ P) : ∑ i ∈ range N, f i p ≤ C := by
    have hs' : 0 < s := by unfold s; positivity
    have h₁ := superpowers (b := b) (h p hp).1 (h p hp).2 hs'
      (tower_room N b J (by unfold J; omega)) le_rfl hw
    exact h₁.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (hs p hp s ha) (by positivity)) _)
  have big (i : ℕ) : ε ≤ ∑ p ∈ P, f i p :=
    le_trans (hx (J+i) (hj i))
      (single_le_sum (f := f i) (fun _ _ => early_nonneg ..) (hq (J+i) (hj i)))
  have ht := sum_le_sum (s := range N) (fun i _ => big i)
  rw [sum_const,card_range,nsmul_eq_mul,sum_comm] at ht
  have hd := sum_le_card_nsmul P (fun p => ∑ i ∈ range N, f i p) C small
  rw [nsmul_eq_mul] at hd
  exact hN.not_ge (ht.trans hd)

theorem dichotomy (P : Finset Ranking)
    (h : ∀ p ∈ P, Function.Injective p ∧ RayFree p) :
    (∃ p ∈ P, Rich p) ∨ Quiet P := by
  by_cases hr : ∃ p ∈ P, Rich p
  · exact .inl hr
  · push Not at hr
    exact .inr (fleet P h (common P (fun p hp => calm (h _ hp).1 (h _ hp).2 (hr _ hp))))

theorem sparse (P : Finset Ranking) {K : ℕ}
    (h : ∀ p ∈ P, Function.Injective p ∧ RayFree p ∧ AtNodes (Beacon.Few K) p) :
    Quiet P :=
  fleet P (fun p hp => ⟨(h p hp).1,(h p hp).2.1⟩)
    ⟨K,1,fun p hp _ hs => budget (h p hp).2.2 hs⟩

end Erdos195.Wake
