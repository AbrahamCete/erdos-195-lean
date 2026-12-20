import Erdos195.PivotSync
import Erdos195.PivotColour

/-!
# The shared-endpoint stencil theorem

On every sufficiently wide, separated family of columns with the
required central and outer flags, two opposed turns occur at one
dyadic split. There is no assumption on a tail or on how many other
integers have already appeared.
-/

namespace Erdos195.Pivot

open Ray Finset

variable {p : Ranking} {n W T D k : ℕ} {A B : ℤ}

private theorem side_power (s : Split k A B) (j : ℕ) :
    Face k A (B+(-3:ℤ)^j*(A-B)) := by
  have he : ∃ t : ℤ, (-3:ℤ)^j = 1+2*t := by
    induction j with
    | zero => exact ⟨0,by norm_num⟩
    | succ i ih =>
      obtain ⟨t,ht⟩ := ih
      exact ⟨-2-3*t,by rw [pow_succ,ht]; ring⟩
  obtain ⟨t,ht⟩ := he
  obtain ⟨r,a,b,_,_,_,ha,hb⟩ := s
  refine ⟨t*(a-b),?_⟩
  rw [ha,hb,ht]
  ring

theorem Stroke.orbit (h : Stroke p n W T D A B) (s : Split k A B)
    (ht : (2:ℤ)^(k+1) ∣ (T:ℤ)) (hd : Repeats D) :
    Nonempty (Orbit p n W T k A B) := by
  let U := fun j : ℕ => B+(-3:ℤ)^j*(A-B)
  obtain ⟨l,r,hl,hr,he⟩ := hd (fun j => compareAt p T (U j) B)
  have size (j : ℕ) (hj : j ≤ r) : ((-3:ℤ)^j).natAbs ≤ 3^D := by
    rw [Int.natAbs_pow]
    exact Nat.pow_le_pow_right (by decide : 3 > 0) (hj.trans hr)
  have bound (j : ℕ) (hj : j < r) : ((-3:ℤ)^j).natAbs * 3 ≤ 3^D := by
    simpa only [pow_succ,Int.natAbs_mul,show (-3:ℤ).natAbs = 3 from rfl] using size (j+1) hj
  refine ⟨{
    S := h.S, r := r, l := l, U := U, lt := hl, split := s, step := ht
    base := by simpa using h.line 0 (Nat.zero_le _)
    range := h.range
    fast := fun j hj => h.line _ ((size _ hj).trans (by omega))
    side := fun j _ => side_power s j
    third := ?_
    last := ?_
    extra := ?_
    match_at := ?_
    status := h.status
    aligned := h.aligned
    repeat_at := ?_ }⟩
  · intro j hj
    rw [show 2*U j-B = B+(2*(-3:ℤ)^j)*(A-B) by unfold U; ring]
    apply h.line
    rw [Int.natAbs_mul,show (2:ℤ).natAbs = 2 from rfl]
    exact Nat.mul_le_mul_left 2 (size j hj.le)
  · intro j hj
    rw [show 3*U j-2*B = B+(3*(-3:ℤ)^j)*(A-B) by unfold U; ring]
    apply h.line
    rw [Int.natAbs_mul,show (3:ℤ).natAbs = 3 from rfl]
    have := bound j hj
    omega
  · intro j hj
    rw [show 3*B-2*U (j+1) = B+(-2*(-3:ℤ)^(j+1))*(A-B) by unfold U; ring]
    apply h.line
    rw [Int.natAbs_mul,show (-2:ℤ).natAbs = 2 from rfl]
    exact Nat.mul_le_mul_left 2 (size (j+1) hj)
  · intro j _
    unfold U
    ring
  · intro i j hi hj
    let x : Columns 59 := ⟨i,mem_Icc.mpr (by omega)⟩
    let y : Columns 59 := ⟨j,mem_Icc.mpr (by omega)⟩
    have H := congrArg (fun c : Matrix => c x y) he
    simpa [compareAt,x,y] using H

def Works (W : ℕ) := ∀ {p : Ranking} {n T : ℕ}, Function.Injective p → Closed p n →
  2^W ∣ T → Grid p n W T → Fork p n W T

/-- Fixed width, uniform in the ranking, cut, and large grid step. -/
theorem stencil : ∃ W : ℕ, 0 < W ∧ Works W := by
  obtain ⟨W,D,hw,hd,h⟩ := strokes
  refine ⟨W,hw,?_⟩
  intro p n T hp hc ht g
  obtain ⟨A,B,hne,hb,⟨a⟩,⟨b⟩⟩ := h p n T
  obtain ⟨k,s⟩ := split_exists hne
  have hk := s.low (hb.trans_lt Nat.lt_two_pow_self)
  have hdiv : (2:ℤ)^(k+1) ∣ (T:ℤ) := by
    have H := dvd_trans (pow_dvd_pow 2 hk) ht
    exact_mod_cast H
  obtain ⟨x⟩ := a.orbit s hdiv hd
  obtain ⟨y⟩ := b.orbit s.symm hdiv hd
  exact ⟨k,hk,A,B,s,x.turn hp hc g,y.turn hp hc g⟩

end Erdos195.Pivot
