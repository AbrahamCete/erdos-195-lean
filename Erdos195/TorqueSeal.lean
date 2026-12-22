import Erdos195.RayMerge
import Mathlib.Data.Finset.Max

/-!
# Simultaneously realizing two prescribed rank cuts

Neither cut is part of the unknown merged clock. A fresh-to-old
arrow is the only additional obstacle to realizing a prescribed
prefix, once literal crossing rectangles have been excluded.
-/

namespace Erdos195.Torque
open RayMerge

/-- U is the A cut, T the B cut. -/
def Past (A B : Ray) (U T : ℕ) (z : ℤ) : Prop :=
  if 0 ≤ z then A z.toNat ≤ U else B (-1-z).toNat ≤ T

def Sealed (A B : Ray) (U T : ℕ) : Prop :=
  ∀ x y, U < A x → B y ≤ T → ¬ Ahead A B x y

def Marked (A B : Ray) (U T x y : ℕ) :=
  Demand A B x y ∨ A x ≤ U ∧ T < B y

variable {A B : Ray} {U T S : ℕ} {p : Ranking}

theorem past_right (i : ℕ) : Past A B U T i ↔ A i ≤ U := by simp [Past]

theorem past_left (i : ℕ) : Past A B U T (-1-i) ↔ B i ≤ T := by
  unfold Past
  split
  · omega
  rw [sub_sub_cancel,Int.toNat_natCast]

theorem sealed_path (n : NoCross A B) (b : Sealed B A T U) :
    Path A B (Marked A B U T) where
  mono := by
    rintro x y u v (h|⟨s,t⟩) i j
    · exact .inl (h.mono i j)
    exact .inr ⟨i.trans s,t.trans_le j⟩
  yes := fun h => .inl h.demand
  no := by
    rintro x y h (m|⟨i,j⟩)
    · exact noCross_iff.mp n x y m h.demand
    exact b _ _ j i h

private theorem early (a : Sealed A B U T) (b : Tracks A B p)
    (k : cross p = Marked A B U T) (q : Function.Injective p)
    {z w : ℤ} (i : Past A B U T z) (j : ¬ Past A B U T w) : p z < p w := by
  by_cases l : 0 ≤ z
  · rw [← Int.toNat_of_nonneg l] at i ⊢
    have e := (past_right _).mp i
    by_cases m : 0 ≤ w
    · rw [← Int.toNat_of_nonneg m] at j ⊢
      exact (b.1 _ _).mp (e.trans_lt (lt_of_not_ge (mt (past_right _).mpr j)))
    rw [show w = -1-↑(-1-w).toNat by omega] at j ⊢
    exact (show cross p _ _ by rw [k]; exact .inr ⟨e,lt_of_not_ge (mt (past_left _).mpr j)⟩)
  rw [show z = -1-↑(-1-z).toNat by omega] at i ⊢
  have e := (past_left _).mp i
  by_cases m : 0 ≤ w
  · rw [← Int.toNat_of_nonneg m] at j ⊢
    have o : U < A w.toNat := lt_of_not_ge (mt (past_right _).mpr j)
    have h : ¬ cross p w.toNat (-1-z).toNat := by
      rw [k]
      rintro (⟨x,y,v,w,s⟩|⟨v,_⟩)
      · exact a x y (o.trans_le v) (w.trans e) s
      omega
    exact lt_of_le_of_ne (le_of_not_gt h) (q.ne (by omega))
  rw [show w = -1-↑(-1-w).toNat by omega] at j ⊢
  exact (b.2 _ _).mp (e.trans_lt (lt_of_not_ge (mt (past_left _).mpr j)))

theorem realize (a : Function.Injective A) (b : Function.Injective B) (c : Clean A) (d : Clean B)
    (s : Sealed A B U T) (t : Sealed B A T U) (n : NoCross A B)
    {y : ℤ} (v : Past A B U T y) :
    ∃ p S, Function.Injective p ∧ FourFree p ∧ Tracks A B p ∧
      (∀ z, p z ≤ S ↔ Past A B U T z) ∧ cross p = Marked A B U T := by
  obtain ⟨p,h,f,o,k⟩ := (sealed_path n t).realize a b c d
  let X : Set ℤ := {z | Past A B U T z}
  have fin : X.Finite := by
    have l := ((Set.finite_Iic U).preimage a.injOn).image fun i : ℕ => (i:ℤ)
    have r := ((Set.finite_Iic T).preimage b.injOn).image fun i : ℕ => -1-(i:ℤ)
    refine (l.union r).subset ?_
    intro z u
    change Past A B U T z at u
    unfold Past at u
    split at u
    · exact .inl ⟨z.toNat,u,by dsimp only; omega⟩
    exact .inr ⟨(-1-z).toNat,u,by dsimp only; omega⟩
  obtain ⟨z,u,max⟩ := Finset.exists_max_image fin.toFinset p ⟨y,fin.mem_toFinset.mpr v⟩
  refine ⟨p,p z,h,f,o,fun w => ⟨?_,fun l => max w (fin.mem_toFinset.mpr l)⟩,k⟩
  intro l
  by_contra j
  exact (early s o k h (fin.mem_toFinset.mp u) j).not_ge l

end Erdos195.Torque
