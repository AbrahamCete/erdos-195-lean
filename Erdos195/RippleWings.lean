import Erdos195.RippleLocal
import Erdos195.RippleLattice

/-!
# Two opposed rank cuts induce a cyclic doubling order

The two pivots need not be equally far from the origin. Distances
larger than the available arm are charged as faults. The two cuts
are at their own pivot ranks; no shared chronological cut is assumed.
-/

namespace Erdos195.Ripple
open RayMerge Finset
noncomputable section

/-- Failures of the two rank tests on one arm. -/
def flaws (A : Ray) (a m : ℕ) : Finset ℕ :=
  (Icc 1 m).filter fun d => ¬ (d ≤ a ∧ A (a-d) < A a ∧ A a < A (a+d))

variable {N a b m : ℕ} [NeZero N] {A B : Ray} {p : Ranking}

def panel (p : Ranking) (b : ℕ) (x : ZMod N) := p (-1 - (b:ℤ) + x.val)

theorem panel_inj (hp : Function.Injective p) (b : ℕ) :
    Function.Injective (panel (N := N) p b) := by
  intro x y he
  have e := hp he
  exact ZMod.val_injective N (by omega)

omit [NeZero N] in
theorem panel_safe (e : N = a+b+1) (h : OnBox p (a+m) (b+m)) :
    Safe (panel (N := N) p b) := by
  intro x d u v t
  unfold Free panel
  rw [ZMod.val_natCast_of_lt (by omega : x < N),
      ZMod.val_natCast_of_lt (by omega : x+d < N),
      ZMod.val_natCast_of_lt (by omega : x+2*d < N),
      ZMod.val_natCast_of_lt t]
  constructor <;> rintro ⟨l,w,r⟩ <;> exact h _ _ _ _ (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) l w r

private theorem left_fails (e : N = a+b+1) (h : OnBox p (a+m) (b+m))
    (ht : Tracks A B p) {x : ZMod N} (t : 1 ≤ x.val) (u : x.val ≤ m)
    (v : 2*m+1 = N) (d : panel p b (2*x) < panel p b x) :
    x.val ∈ flaws B b m := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨t,u⟩,?_⟩
  rintro ⟨l,w,r⟩
  have f := (ht.2 _ _).mp w
  have g := (ht.2 _ _).mp r
  unfold left at f g
  unfold panel at d
  have o : (2*x).val = 2*x.val := by
    have H := ZMod.val_natCast_of_lt (show 2*x.val < N by omega)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val] using H
  rw [o,show -1-(b:ℤ)+x.val = -1-((b-x.val:ℕ):ℤ) by omega] at d
  exact h _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) d f g

private theorem right_fails (e : N = a+b+1) (h : OnBox p (a+m) (b+m))
    (ht : Tracks A B p) {x : ZMod N} (t : m < x.val)
    (v : 2*m+1 = N) (d : panel p b (2*x) < panel p b x) :
    N-x.val ∈ flaws A a m := by
  have lt := x.val_lt
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rintro ⟨l,w,r⟩
  have f := (ht.1 _ _).mp w
  have g := (ht.1 _ _).mp r
  unfold right at f g
  unfold panel at d
  have o : (2*x).val = 2*x.val-N := by
    have H := ZMod.val_natCast_of_lt (show 2*x.val-N < N by omega)
    rwa [Nat.cast_sub (by omega : N ≤ 2*x.val),Nat.cast_mul,Nat.cast_ofNat,
      ZMod.natCast_zmod_val,ZMod.natCast_self,sub_zero] at H
  rw [o,show -1-(b:ℤ)+x.val = ((a-(N-x.val):ℕ):ℤ) by omega] at d
  exact h _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) d f g

theorem charges (e : N = a+b+1) (v : 2*m+1 = N)
    (h : OnBox p (a+m) (b+m)) (ht : Tracks A B p) :
    (debt (panel (N := N) p b) (2 * ·)).card ≤
      (flaws A a m).card + (flaws B b m).card := by
  let L : ℕ → ZMod N := fun d => (d : ZMod N)
  let R : ℕ → ZMod N := fun d => ((N-d:ℕ) : ZMod N)
  have S : debt (panel p b) (2 * ·) ⊆ (flaws A a m).image R ∪ (flaws B b m).image L := by
    intro x hx
    have d := (mem_filter.mp hx).2
    have z : x ≠ 0 := by
      intro q
      simp only [q,mul_zero,lt_self_iff_false] at d
    rcases le_or_gt x.val m with j|j
    · have lo : 1 ≤ x.val := by
        by_contra! h
        have E : x.val = 0 := by omega
        exact z (ZMod.val_injective _ (by simpa using E))
      exact mem_union_right _ (mem_image.mpr
        ⟨x.val,left_fails e h ht lo j v d,ZMod.natCast_zmod_val x⟩)
    · apply mem_union_left
      refine mem_image.mpr ⟨N-x.val,right_fails e h ht j v d,?_⟩
      unfold R
      rw [Nat.sub_sub_self x.val_lt.le,ZMod.natCast_zmod_val]
  exact (card_le_card S).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

end
end Erdos195.Ripple
