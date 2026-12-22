import Erdos195.BranchStart

/-! # The first visit to either distant slow side -/

namespace Erdos195.Branch
open Beacon

theorem Grid.crash {M : Budget} {k : ℕ} (v : Grid M k) (lv : v.Live 28)
    (e : v.Ring 9) (w : v.flip.Ring 9) : False := by
  classical
  obtain ⟨j,hj⟩ := lv.phase
  have := hj.bit
  obtain ⟨A,ha,h₁⟩ := v.prepare lv e hj
  obtain ⟨B,hb,h₂⟩ := v.flip.prepare lv.flip w (v.opposed lv hj)
  let R := max A B
  let Q (n : ℕ) := (∃ x, v.q x = n ∧ R ≤ v.u x ∧ x%2 ≠ j) ∨
    (∃ y, v.flip.q y = n ∧ R ≤ v.flip.u y ∧ y%2 ≠ 1-j)
  have he : ∃ n, Q n := by
    let x := 2*(R+|v.r|)+1-j
    have := le_mul_of_one_le_left (show 0 ≤ x by unfold x R;rw [abs_eq_max_neg];omega)
      (Grid.step (k := k))
    refine ⟨_,.inl ⟨x,rfl,?_,by unfold x;omega⟩⟩
    unfold Grid.u
    unfold x R at *
    rw [abs_eq_max_neg] at *
    omega
  rcases Nat.find_spec he with ⟨x,hx,ht,hp⟩|⟨y,hy,ht,hp⟩
  · apply h₁ _ ((le_max_left _ _).trans ht) hp
    intro a hh hs
    by_contra! h
    apply Nat.find_min he (m := v.q a) (hh.trans_eq hx)
    exact .inr ⟨-a,by rw [Grid.flip_q,neg_neg],by rw [Grid.flip_u,neg_neg];omega,by omega⟩
  · apply h₂ _ ((le_max_right _ _).trans ht) hp
    intro a hh hs
    by_contra! h
    apply Nat.find_min he (m := v.flip.q a) (hh.trans_eq hy)
    rw [Grid.flip_u] at h
    exact .inl ⟨-a,(v.flip_q a).symm,by omega,by omega⟩

theorem Grid.impossible {M : Budget} {k : ℕ} (v : Grid M k)
    (e : Split v.w) (w : Split v.flip.w) (lv : v.Live 28) : False :=
  v.crash lv (v.ring 9 lv e) (v.flip.ring 9 lv.flip w)

/-- A mass of exceptional cells of at most 2⁻²⁸ at the root cannot
prevent the two children from returning. -/
theorem overdrawn {M : Budget} {p : Ranking} {w : Weight}
    (hm : 10^26 ≤ M.scale) (ha : Fuel p M w) (hb : Fuel (rev p) M (reverse w))
    (hw : w 0 0 * 2^28 ≤ 1) : False :=
  Grid.impossible (show Grid M 0 from ⟨p,0,hm,w,ha.grant,hb.grant⟩) ha.bound hb.bound hw

theorem no_budget {p : Ranking} {M : Budget} (hm : 10^26 ≤ M.scale)
    (hp : Compass p) : ¬Deny p M := fun h =>
  overdrawn hm (unrestricted hp (.inl h)) (unrestricted hp.rev (.inl h.rev)) (by simp)

theorem no_supply {p : Ranking} {M : Budget} (hm : 10^26 ≤ M.scale)
    (hp : Compass p) (e : Ample p M) (w : Ample (rev p) M) : False :=
  overdrawn hm (unrestricted hp (.inr e)) (unrestricted hp.rev (.inr w)) (by simp)

end Erdos195.Branch
