import Erdos195.BeaconReach

/-! # Simultaneous short comparisons at any finite list of fixed meshes -/

namespace Erdos195.Beacon
open Chord

variable {p : Ranking} {G b T d x y z C : ℤ} {K n : ℕ}

structure Tone (p : Ranking) (d T C : ℤ) : Prop where
  phase : ∀ x y z, T ≤ x → T ≤ y → y = x+d*z →
    (Fast p d y ↔ if z%2 = 0 then Fast p d x else ¬Fast p d x)
  chord : ∀ x y z, T+C*|y-x| ≤ x → T+C*|y-x| ≤ y → y = x+d*z → z%2 = 1 →
    (p x < p y ↔ Fast p d x)

theorem Tone.weaken {U : ℤ} (h : Tone p d T C) (ht : T ≤ U) : Tone p d U C :=
  ⟨fun x y z a b => h.phase x y z (by omega) (by omega),
   fun x y z a b => h.chord x y z (by omega) (by omega)⟩

theorem Tone.swap (h : Tone p d T C) (hx : T ≤ x) (hy : T ≤ y)
    (e : y=x+d*z) (ho : z%2=1) : Fast p d y ↔ ¬Fast p d x := by
  rw [h.phase x y z hx hy e,ite_eq_right (by omega : ¬z%2=0)]

theorem Tone.same (h : Tone p d T C) (hx : T ≤ x) (hy : T ≤ y)
    (e : y=x+d*z) (ho : z%2=0) : Fast p d y ↔ Fast p d x := by
  rw [h.phase x y z hx hy e,ite_eq_left ho]

theorem Budget.unit (h : Budget p K) (hb : 64*(4*(K:ℤ)+1) ≤ b) :
    ∃ T : ℤ, Tone p 1 T (b*b) := by
  obtain ⟨T,ht⟩ := h.flat
  have pf (x y z : ℤ) (hx : T ≤ x) (hy : T ≤ y) (e : y = x+1*z) :=
    (ht T (max x y) le_rfl).phase (by decide : (0:ℤ)<1) one (by decide)
      ⟨hx,le_max_left _ _⟩ ⟨hy,le_max_right _ _⟩ e
  refine ⟨T,pf,?_⟩
  intro x y z hx hy he ho
  rw [one_mul] at he
  have ht' : 0 ≤ b*b*|y-x| := mul_nonneg (mul_self_nonneg b) (abs_nonneg _)
  have hg : 1 ≤ |y-x| := by rw [abs_eq_max_neg]; omega
  have reach := h.reach hg hb
  have hf := pf x y z (by omega) (by omega) (by omega)
  rw [ite_eq_right (by omega : ¬z%2=0)] at hf
  constructor
  · intro hm
    by_contra hn
    exact hm.not_ge (reach y x (by omega) (by rw [abs_sub_comm])
      (ht _ _ (by omega)) (hf.mpr hn)).le
  · exact reach x y (by omega) le_rfl (ht _ _ (by omega))

theorem Tone.up (h : ∀ j, 0 ≤ j → j < 2 → Tone (child p j) d T C) :
    Tone p (2*d) (2*T+1) C := by
  constructor
  · intro x y z hx hy he
    let j := x%2
    have hz : y=2*(x/2+d*z)+j := by rw [mul_assoc] at he; unfold j; omega
    have t := (h j (by unfold j; omega) (by unfold j; omega)).phase
      (x/2) (x/2+d*z) z (by omega) (by unfold j at hz; omega) rfl
    unfold Fast child at t
    rw [show 2*(x/2+d*z+d)+j=y+2*d by omega,hz.symm,
      show 2*(x/2+d)+j=x+2*d by unfold j; omega,show 2*(x/2)+j=x by unfold j; omega] at t
    exact t
  · intro x y z hx hy he ho
    let j := x%2
    have hz : y=2*(x/2+d*z)+j := by rw [mul_assoc] at he; unfold j; omega
    have h₀ : |y-x| = 2*|x/2+d*z-x/2| := by
      simp only [abs_eq_max_neg]
      unfold j at hz
      omega
    rw [h₀,mul_left_comm C 2] at hx hy
    have t := (h j (by unfold j; omega) (by unfold j; omega)).chord
      (x/2) (x/2+d*z) z (by omega) (by unfold j at hz; omega) rfl ho
    unfold Fast child at t
    rw [hz.symm,show 2*(x/2+d)+j=x+2*d by unfold j; omega,
      show 2*(x/2)+j=x by unfold j; omega] at t
    exact t

theorem Budget.tone (h : Budget p K) (hb : 64*(4*(K:ℤ)+1) ≤ b) (n : ℕ) :
    ∃ T : ℤ, Tone p (2^n) T (b*b) := by
  induction n generalizing p with
  | zero => rw [pow_zero]; exact h.unit hb
  | succ n ih =>
    obtain ⟨A,hA⟩ := ih (h.down 0)
    obtain ⟨B,hB⟩ := ih (h.down 1)
    rw [pow_succ']
    refine ⟨2*max A B+1,Tone.up ?_⟩
    intro j hj hj'
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact hA.weaken (le_max_left _ _)
    · exact hB.weaken (le_max_right _ _)

theorem Budget.cadence (h : Budget p K) (hb : 64*(4*(K:ℤ)+1) ≤ b) (n : ℕ) :
    ∃ T : ℤ, ∀ i : ℕ, i ≤ n → Tone p (2^i) T (b*b) := by
  induction n with
  | zero =>
    obtain ⟨T,hT⟩ := h.tone hb 0
    exact ⟨T,fun i hi => by rwa [show i=0 by omega]⟩
  | succ n ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := h.tone hb (n+1)
    refine ⟨max A B,fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl|ht
    · exact hB.weaken (le_max_right _ _)
    · exact (hA i (by omega)).weaken (le_max_left _ _)

end Erdos195.Beacon
