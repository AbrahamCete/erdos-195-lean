import Erdos195.BridgeCut

/-!
# Linear finite-to-infinite extension for directional orders

Agreement is on every pair in the core. In particular we need neither
compactness nor any check on the unbounded complement.
-/

namespace Erdos195.Direction

def sub (R : RelationZ) (j : ℤ) : RelationZ := fun x y => R (2*x+j) (2*y+j)

private theorem child {R : RelationZ} {n i : ℤ} (w : Broad R n)
    (hi : 0 ≤ i) (hi' : i < 2) : Broad (sub R i) ((n-i)/2) := by
  unfold Broad at w ⊢
  unfold sub
  simpa only [add_comm i] using
    w.affine i (d := 2) (by decide)
      (A := -120000*((n-i)/2)) (B := 120001*((n-i)/2)) (by omega) (by omega)

private theorem fast {R P : RelationZ} {j n : ℤ} {A : ℤ → Prop}
    (hn : 0 < n) (hj : 0 ≤ j) (hj' : j < 2) (ha : ∀ x y, x ≤ y → A y → A x)
    (w : Broad R n)
    (ht : ∀ x y, -8*n ≤ x → x ≤ 8*n → -8*n ≤ y → y ≤ 8*n →
      x%2 = j → y%2 ≠ j → (R x y ↔ A x))
    (hP : Directional P) (hPM : Match (sub R j) P ((n-j)/2)) :
    ∃ (C : ℤ → Prop) (S : RelationZ), (∀ x y, x ≤ y → C y → C x) ∧
      (∀ x : ℤ, 0 ≤ x → x ≤ n → x%2 = j → (C x ↔ A x)) ∧
      Directional S ∧ Cuts S (fun z => C (2*z+j)) ∧ Match (sub R j) S ((n-j)/2) := by
  let m := (n-j)/2
  by_cases hl : A j
  swap
  · exact ⟨fun _ => False,P,fun _ _ _ h => h,
      fun x _ _ he => iff_of_false id (mt (ha j x (by omega)) hl),hP,
      fun _ _ h => h.elim,hPM⟩
  by_cases hu : A (2*m+j)
  · exact ⟨fun _ => True,P,fun _ _ _ _ => trivial,
      fun x _ _ he => iff_of_true trivial (ha x _ (by unfold m; omega) hu),hP,
      fun _ _ _ h => (h trivial).elim,hPM⟩
  have hm : 0 < m := by
    by_contra ht'
    exact hu (ha _ _ (by omega) hl)
  have he : Bridge (sub R j) (fun z => A (2*z+j)) m := by
    refine ⟨hm, child w hj hj',fun _ _ h => ha _ _ (by omega),by simpa using hl,hu,?_⟩
    intro x y hx hx' hy hy' ax ay
    unfold m at hx hx' hy hy'
    have h₁ := (ht (2*x+j) (1-j) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)).mpr ax
    have h₂ := (ht (2*y+j) (1-j) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)).not.mpr ay
    unfold Broad at w
    exact w.trans h₁ ((w.total (by omega : 2*y+j ≠ 1-j)).resolve_left h₂)
  obtain ⟨S,hS,hc,hM⟩ := he.extend
  exact ⟨A,S,ha,fun _ _ _ _ => Iff.rfl,hS,hc,hM⟩

private theorem paste {R P Q : RelationZ} {j n : ℤ} {A C : ℤ → Prop}
    (w : Broad R n) (hj : 0 ≤ j) (hj' : j < 2)
    (ht : ∀ x y, -8*n ≤ x → x ≤ 8*n → -8*n ≤ y → y ≤ 8*n →
      x%2 = j → y%2 ≠ j → (R x y ↔ A x))
    (hc : ∀ x : ℤ, 0 ≤ x → x ≤ n → x%2 = j → (C x ↔ A x))
    (hm : Match (sub R j) P ((n-j)/2))
    (hk : Match (sub R (1-j)) Q ((n-(1-j))/2)) :
    Match R (Wrap j C P Q) n := by
  intro x y hx hx' hy hy'
  by_cases px : x%2 = j <;> by_cases py : y%2 = j <;> simp only [Wrap,px,py,↓reduceIte]
  · have hh := hm (x/2) (y/2) (by omega) (by omega) (by omega) (by omega)
    unfold sub at hh
    rwa [show 2*(x/2)+j = x by omega,show 2*(y/2)+j = y by omega] at hh
  · rw [ht x y (by omega) (by omega) (by omega) (by omega) px py,hc x hx hx' px]
  · unfold Broad at w
    rw [w.flip (by omega : y ≠ x),ht y x (by omega) (by omega) (by omega) (by omega) py px,
      hc y hy hy' py]
  · have hh := hk (x/2) (y/2) (by omega) (by omega) (by omega) (by omega)
    unfold sub at hh
    rwa [show 2*(x/2)+(1-j) = x by omega,show 2*(y/2)+(1-j) = y by omega] at hh

/-- Linear interpolation on the entire nonnegative core [0,n]. -/
theorem interpolate {R : RelationZ} (n : ℕ) (w : Broad R n) :
    ∃ S : RelationZ, Directional S ∧ Match R S n := by
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      let S := Fold.Before (fun _ _ => 0) {z : ℤ | ¬ True}
      have hs : Directional S := fold_directional _ _ (fun _ _ _ _ => trivial)
      refine ⟨S,hs,?_⟩
      intro x y hx hx' hy hy'
      unfold Broad at w
      rw [show y = x by omega]
      exact iff_of_false (fun h => w.asymm h h) (fun h => hs.asymm h h)
    have recur (i : ℤ) (hi : 0 ≤ i) (hi' : i < 2) :
        ∃ S, Directional S ∧ Match (sub R i) S (((n:ℤ)-i)/2) := by
      have hh := ih (((n:ℤ)-i)/2).toNat (by omega) (R := sub R i)
      rw [Int.toNat_of_nonneg (by omega)] at hh
      exact hh (child w hi hi')
    have hw := w
    unfold Broad at hw
    obtain ⟨j,A,hj,hj',ha,ht⟩ := local_sandwich hw (M := 8*n) (by omega) (by omega) (by omega)
    rw [show -(8*(n:ℤ)) = -8*(n:ℤ) by ring] at ht
    obtain ⟨F,hF,hFM⟩ := recur j hj hj'
    obtain ⟨Q,hQ,hq⟩ := recur (1-j) (by omega) (by omega)
    obtain ⟨C,P,hc,he,hP,hpc,hp⟩ := fast (by omega) hj hj' ha w ht hF hFM
    have hs : Seam j C P Q := ⟨hj,hj',hc,hP,hQ,hpc⟩
    exact ⟨_,hs.directional,paste w hj hj' ht he hp hq⟩

/-- Exact test for any given core comparisons. -/
theorem extend_iff {R : RelationZ} (n : ℕ) :
    (∃ S, Directional S ∧ Match R S n) ↔ (∃ S, Broad S n ∧ Match R S n) := by
  constructor
  · rintro ⟨S,hs,hm⟩
    exact ⟨S,⟨hs.toLine,fun x d _ hd _ => hs.falling x d hd,
      fun x d _ hd _ => hs.rising x d hd⟩,hm⟩
  · rintro ⟨S,hs,hm⟩
    obtain ⟨T,ht,hM⟩ := interpolate n hs
    exact ⟨T,ht,fun x y hx hx' hy hy' =>
      (hm x y hx hx' hy hy').trans (hM x y hx hx' hy hy')⟩

end Erdos195.Direction
