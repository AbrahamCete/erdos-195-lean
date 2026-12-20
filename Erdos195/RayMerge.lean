import Erdos195.RayDemands

/-!
# Canonical gluing of two countable rays

For a path of cross comparisons, add to each rank the least opposite rank
which must follow that point. On either side of a cross comparison exactly
one of the two opposite thresholds is passed. The two sums cannot tie.
-/

namespace Erdos195.RayMerge

variable {A B A' B' : Ray} {R : ℕ → ℕ → Prop} {p : Ranking}

def Same (A A' : Ray) : Prop := ∀ i j, A i < A j ↔ A' i < A' j

theorem Same.refl (A : Ray) : Same A A := fun _ _ => Iff.rfl

theorem Same.symm (h : Same A A') : Same A' A := fun i j => (h i j).symm

theorem Same.le_iff (h : Same A A') (i j : ℕ) : A i ≤ A j ↔ A' i ≤ A' j :=
  not_lt.symm.trans ((not_congr (h j i)).trans not_lt)

theorem Same.inj (h : Same A A') (ha : Function.Injective A) : Function.Injective A' := by
  intro i j he
  exact ha (le_antisymm ((h.le_iff i j).mpr he.le) ((h.le_iff j i).mpr he.ge))

theorem Same.clean (h : Same A A') (ha : Clean A) : Clean A' :=
  fun i j k l h₁ h₂ h₃ h₄ h₅ =>
    ha i j k l h₁ h₂ ((h i j).mpr h₃) ((h j k).mpr h₄) ((h k l).mpr h₅)

theorem Same.ahead (h : Same A A') (g : Same B B') (x y : ℕ) :
    Ahead A B x y ↔ Ahead A' B' x y := by
  unfold Same at h g
  simp only [Ahead, h, g]

/-- The order on either ray is exactly the prescribed one. -/
def Tracks (A B : Ray) (p : Ranking) : Prop :=
  Same A (right p) ∧ Same B (left p)

def cross (p : Ranking) (x y : ℕ) : Prop := right p x < left p y

theorem Tracks.path (ht : Tracks A B p) (hi : Function.Injective p) (hf : FourFree p) :
    Path A B (cross p) where
  mono := fun hxy ha hb =>
    lt_of_le_of_lt ((ht.1.le_iff _ _).mp ha) (lt_of_lt_of_le hxy ((ht.2.le_iff _ _).mp hb))
  yes := fun hd => ((split_iff hi).mp hf).2.2.1 _ _ ((ht.1.ahead ht.2 _ _).mp hd)
  no := fun hd hc =>
    not_lt_of_ge (((split_iff hi).mp hf).2.2.2 _ _ ((ht.2.ahead ht.1 _ _).mp hd)).le hc

theorem Tracks.free (ht : Tracks A B p) (hi : Function.Injective p)
    (ca : Clean A) (cb : Clean B) (h : Path A B (cross p)) : FourFree p := by
  apply (split_iff hi).mpr
  refine ⟨ht.1.clean ca, ht.2.clean cb, ?_, ?_⟩
  · intro x y hd
    exact h.yes ((ht.1.ahead ht.2 _ _).mpr hd)
  · intro y x hd
    have hn := h.no ((ht.2.ahead ht.1 _ _).mpr hd)
    exact lt_of_le_of_ne (le_of_not_gt hn) (fun he => by
      have := hi (show p (-1-y) = p x from he)
      omega)

/-- Read two ray clocks as one integer rank function. -/
def sum (A B : Ray) : Ranking :=
  fun z => if 0 ≤ z then A z.toNat else B (-1-z).toNat

@[simp] theorem sum_right (A B : Ray) : right (sum A B) = A := by
  funext x
  simp [sum, right]

@[simp] theorem sum_left (A B : Ray) : left (sum A B) = B := by
  funext x
  simp only [sum, left, show ¬ (0 : ℤ) ≤ -1-x by omega, ite_false, sub_sub_cancel,
    Int.toNat_natCast]

theorem sum_inj (ha : Function.Injective A) (hb : Function.Injective B)
    (hd : ∀ i j, A i ≠ B j) : Function.Injective (sum A B) := by
  intro x y he
  unfold sum at he
  split_ifs at he
  · have := ha he
    omega
  · exact (hd _ _ he).elim
  · exact (hd _ _ he.symm).elim
  · have := hb he
    omega

noncomputable def Path.clock (h : Path A B R) (ha : Function.Injective A) : Ray :=
  fun x => A x + h.threshold ha x

theorem Path.clock_same (h : Path A B R) (ha : Function.Injective A) :
    Same A (h.clock ha) := by
  intro x y
  unfold clock
  constructor
  · intro hxy
    exact Nat.add_lt_add_of_lt_of_le hxy (h.threshold_mono ha hxy.le)
  · intro hxy
    exact lt_of_not_ge (fun hn => not_lt_of_ge (Nat.add_le_add hn (h.threshold_mono ha hn)) hxy)

theorem Path.clocks (h : Path A B R) (ha : Function.Injective A)
    (hb : Function.Injective B) (x y : ℕ) :
    (R x y ∧ h.clock ha x < h.flip.clock hb y) ∨
    (¬ R x y ∧ h.flip.clock hb y < h.clock ha x) := by
  have hy := h.threshold_iff ha x y
  have hx := h.flip.threshold_iff hb y x
  unfold clock
  by_cases hr : R x y
  · left
    refine ⟨hr, ?_⟩
    have := hy.mpr hr
    have : A x < h.flip.threshold hb y := not_le.mp (fun h₀ => hx.mp h₀ hr)
    omega
  · right
    refine ⟨hr, ?_⟩
    have : h.flip.threshold hb y ≤ A x := hx.mpr hr
    have := not_le.mp (mt hy.mp hr)
    omega

/-- All feasible paths lift to genuine proper integer rankings. -/
theorem Path.realize (h : Path A B R) (ha : Function.Injective A)
    (hb : Function.Injective B) (ca : Clean A) (cb : Clean B) :
    ∃ p, Function.Injective p ∧ FourFree p ∧ Tracks A B p ∧ cross p = R := by
  let q := sum (h.clock ha) (h.flip.clock hb)
  have ht : Tracks A B q := by
    simpa only [Tracks, q, sum_right, sum_left] using And.intro (h.clock_same ha)
      (h.flip.clock_same hb)
  have hi : Function.Injective q := by
    apply sum_inj ((h.clock_same ha).inj ha) ((h.flip.clock_same hb).inj hb)
    intro x y
    rcases h.clocks ha hb x y with ⟨_,hl⟩ | ⟨_,hl⟩
    · exact hl.ne
    · exact hl.ne'
  have he : cross q = R := by
    funext x y
    apply propext
    simp only [cross, q, sum_right, sum_left]
    rcases h.clocks ha hb x y with ⟨hr,hl⟩ | ⟨hr,hl⟩
    · exact iff_of_true hl hr
    · exact iff_of_false (not_lt_of_ge hl.le) hr
  exact ⟨q, hi, ht.free hi ca cb (by rwa [he]), ht, he⟩

/-- Extremal merges realize every forced comparison, simultaneously, and
none of the optional comparisons in the chosen direction. -/
theorem extremal (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : Clean A) (cb : Clean B) (hn : NoCross A B) :
    (∃ p, Function.Injective p ∧ FourFree p ∧ Tracks A B p ∧ cross p = Demand A B) ∧
    (∃ p, Function.Injective p ∧ FourFree p ∧ Tracks A B p ∧ cross p = dual (Demand B A)) :=
  ⟨hn.minimal.realize ha hb ca cb, hn.flip.minimal.flip.realize ha hb ca cb⟩

/-- The existence of a four-free merge has a purely finitary obstruction. -/
theorem merge_iff (ha : Function.Injective A) (hb : Function.Injective B) :
    (∃ p, Function.Injective p ∧ FourFree p ∧ Tracks A B p) ↔
      Clean A ∧ Clean B ∧ NoCross A B := by
  constructor
  · rintro ⟨p,hi,hf,ht⟩
    obtain ⟨hu,hv,_⟩ := (split_iff hi).mp hf
    exact ⟨ht.1.symm.clean hu, ht.2.symm.clean hv, (ht.path hi hf).noCross⟩
  rintro ⟨ca,cb,hn⟩
  obtain ⟨p,hi,hf,ht,_⟩ := (extremal ha hb ca cb hn).1
  exact ⟨p,hi,hf,ht⟩

end Erdos195.RayMerge

open Erdos195.RayMerge in
theorem Erdos195.three_iff_no_cross :
    3 = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} ↔
      ∃ A B : Ray, Function.Injective A ∧ Function.Injective B ∧
        Clean A ∧ Clean B ∧ NoCross A B := by
  rw [Erdos195.three_iff]
  constructor
  · rintro ⟨p,hi,hf⟩
    exact ⟨right p, left p, right_inj hi, left_inj hi,
      (merge_iff (right_inj hi) (left_inj hi)).mp
      ⟨p,hi,hf,Same.refl _,Same.refl _⟩⟩
  rintro ⟨A,B,ha,hb,h⟩
  obtain ⟨p,hi,hf,_⟩ := (merge_iff ha hb).mpr h
  exact ⟨p,hi,hf⟩
