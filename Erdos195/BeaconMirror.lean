import Erdos195.BeaconPhase

/-! # Two long reflections under the line budget -/

namespace Erdos195.Beacon
open Chord

variable {p : Ranking} {x y j k : ℤ} {K : ℕ}

theorem prior (hp : Function.Injective p) (n : ℕ) :
    ∃ B : ℤ, ∀ b, B ≤ b → n ≤ p b := by
  classical
  obtain ⟨B,h⟩ := tail (finite_pre hp n).toFinset
  exact ⟨B,fun b hb => le_of_not_gt (fun he =>
    h b hb ((finite_pre hp n).mem_toFinset.mpr he))⟩

theorem Compass.flipback (h : Compass p) (hxy : p x < p y)
    (ht : p (2*y-x) < p (3*y-2*x)) : p (2*y-x) < p y := by
  have he : x ≠ y := by rintro rfl; exact lt_irrefl _ hxy
  exact (lt_or_gt_of_ne (h.inj.ne (show 2*y-x ≠ y by omega))).resolve_right
    (fun h' => h.free x y hxy h' ht)

theorem Compass.boost (h : Compass p) (f : Phase p j) :
    ∃ T : ℤ, 2 ≤ T ∧ ∀ b, T ≤ b → b%2 ≠ j → p (2*b-j) < p b := by
  obtain ⟨A,ha⟩ := prior h.inj (p j+1)
  obtain ⟨B,_,hb⟩ := h.inner 1 le_rfl
  obtain ⟨S,hs⟩ := f.eventual
  refine ⟨max 2 (max S (max A B)),by omega,?_⟩
  intro b h₀ h₁
  have := f.bit
  apply Compass.flipback h (x := j) (ha _ (by omega))
  apply hb _ _ (by omega) (by omega) _ (by omega) ((hs _ (by omega)).mpr (by omega))
  rw [abs_eq_max_neg,one_mul]
  omega

/-- A negative point of a chosen residue reaches across a positive
centre. On this leg we ask for the third point's second sign. -/
theorem Compass.positive (h : Compass p) (f : Phase p j) (q : Phase (child p j) k) :
    ∃ T : ℤ, ∀ b M, T ≤ b → 0 ≤ M → b%2 ≠ j → (2*b+M)%4 = j+2*k →
      p (-M) < p b → p (2*b+M) < p b := by
  obtain ⟨A,ha⟩ := f.eventual
  obtain ⟨B,_,hb⟩ := h.long 3 (by decide)
  obtain ⟨S,hs⟩ := q.second
  refine ⟨max 1 (max S (max A B)),?_⟩
  intro b M h₀ h₁ h₂ h₃ h₄
  have := f.bit
  have := q.bit
  rw [← sub_neg_eq_add]
  apply Compass.flipback h h₄
  simp only [sub_neg_eq_add,mul_neg]
  apply hb _ _ (by omega) (by omega) _ (by omega) ((ha _ (by omega)).mpr (by omega))
    (.inl ((hs _ (by omega) (by omega)).mpr (by omega)))
  rw [abs_eq_max_neg]
  omega

/-- Return across the same positive centre on the opposite ray. On
this leg we ask for the *fourth* point's second sign. -/
theorem Compass.negative (h : Compass p) (f : Phase (Beacon.rev p) j)
    (q : Phase (child (Beacon.rev p) (1-j)) k) :
    ∃ T : ℤ, ∀ b X, T ≤ b → 3*b ≤ X → X%2=j → (b+1-j+2*k)%4=0 →
      p X < p b → p (2*b-X) < p b := by
  obtain ⟨A,ha⟩ := f.eventual
  obtain ⟨B,_,hb⟩ := h.rev.long 3 (by decide)
  obtain ⟨S,hs⟩ := q.second
  refine ⟨max 1 (max S (max A B)),?_⟩
  intro b X h₀ h₁ h₂ h₃ h₄
  have := f.bit
  have := q.bit
  apply Compass.flipback h h₄
  have hr := hb (X-2*b) (2*X-3*b) (by omega) (by omega)
  have he : |2*X-3*b-(X-2*b)| ≤ 3*min (X-2*b) (2*X-3*b) := by
    rw [abs_eq_max_neg]
    omega
  have ht := hr he (by omega) ((ha _ (by omega)).mpr (by omega))
    (.inr (mt (hs _ (by omega) (by omega)).mp (by omega)))
  unfold Beacon.rev at ht
  rwa [show -(X-2*b)=2*b-X by omega,show -(2*X-3*b)=3*b-2*X by omega] at ht

theorem flipback (h : Budget p K) (hxy : p x < p y)
    (ht : p (2*y-x) < p (3*y-2*x)) : p (2*y-x) < p y :=
  Compass.flipback h.compass hxy ht

theorem Budget.boost (h : Budget p K) (f : Phase p j) :
    ∃ T : ℤ, 2 ≤ T ∧ ∀ b, T ≤ b → b%2 ≠ j → p (2*b-j) < p b :=
  Compass.boost h.compass f

theorem Budget.positive (h : Budget p K) (f : Phase p j) (q : Phase (child p j) k) :
    ∃ T : ℤ, ∀ b M, T ≤ b → 0 ≤ M → b%2 ≠ j → (2*b+M)%4 = j+2*k →
      p (-M) < p b → p (2*b+M) < p b :=
  Compass.positive h.compass f q

theorem Budget.negative (h : Budget p K) (f : Phase (Beacon.rev p) j)
    (q : Phase (child (Beacon.rev p) (1-j)) k) :
    ∃ T : ℤ, ∀ b X, T ≤ b → 3*b ≤ X → X%2=j → (b+1-j+2*k)%4=0 →
      p X < p b → p (2*b-X) < p b :=
  Compass.negative h.compass f q

end Erdos195.Beacon
