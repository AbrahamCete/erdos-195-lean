import Erdos195.RotorEdge

/-!
# Forced runs of same-sign inversions

For every requested length one step bound serves all rankings, all
translations and all nonzero dilations. Even the additive margin can
be chosen after the step bound, subject only to a lower bound.
-/

namespace Erdos195.Rotor

variable {p : Ranking} {k W : ℕ}

theorem Pool.run (hw : Pool k W) (hk : 0 < k)
    (hi : Function.Injective p) (h4 : FourFree p) (l J : ℤ)
    (hj : 10000*((W:ℤ)+1) ≤ J) : Run p k W l J := by
  obtain ⟨t,ht⟩ := horizon p (5*J).natAbs
  obtain ⟨M,hM⟩ := radius hi t
  let n := (M:ℤ)+l.natAbs+1
  have past : History p n J := by
    intro a z ha ha' hz
    unfold n at hz
    exact (ht a (by omega)).trans_le (hM z (by omega))
  apply Run.mono (n := n) _ (by unfold n; omega)
  by_contra he
  exact Base.impossible (p := p) (k := k) (W := W) (n := n) (J := J)
    ⟨hi,h4,hw,hk,he,past,by unfold n; omega,hj⟩

theorem spray (k : ℕ) (hk : 0 < k) :
    ∃ W : ℕ, 0 < W ∧ ∀ (p : Ranking), Function.Injective p → FourFree p →
    ∀ n J : ℤ, 10000*((W:ℤ)+1) ≤ J → Run p k W n J := by
  obtain ⟨W,hw⟩ := pool k
  exact ⟨W,hw.pos,fun _ => hw.run hk⟩

theorem lattice (k : ℕ) (hk : 0 < k) :
    ∃ W : ℕ, 0 < W ∧ ∀ (p : Ranking), Function.Injective p → FourFree p →
    ∀ a d : ℤ, d ≠ 0 → ∀ n J : ℤ, 10000*((W:ℤ)+1) ≤ J →
      Run (fun x => p (a+d*x)) k W n J := by
  obtain ⟨W,hw,h⟩ := spray k hk
  exact ⟨W,hw,fun _ hi h4 a d hd =>
    h _ (affine_inj hi a hd) (affine_fourFree h4 a d)⟩

/-- In particular, class zero cannot always win even on this sparse
selection of same-sign comparisons. -/
theorem one (hi : Function.Injective p) (h4 : FourFree p) (n D : ℤ) :
    ∃ x y : ℤ, n ≤ (x.natAbs:ℤ) ∧ n ≤ (y.natAbs:ℤ) ∧
      ((0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) ∧ x%4 = 0 ∧ y%4 ≠ 0 ∧
      (x.natAbs:ℤ)+D ≤ 2*(y.natAbs:ℤ) ∧
      (y%2 = 1 → 2*(x.natAbs:ℤ)+D ≤ 3*(y.natAbs:ℤ)) ∧ p y < p x := by
  obtain ⟨W,_,h⟩ := spray 1 (by decide)
  obtain ⟨x,y,u,v,d,_,_,_,hr⟩ := h p hi h4 n (10000*(W+1:ℤ)+D.natAbs) (by omega)
  have he := hr 0 (by decide)
  simp only [Nat.cast_zero,mul_zero,add_zero] at he
  obtain ⟨⟨a,b,c,e,g⟩,hp⟩ := he
  exact ⟨x,y,a,b,c,e,by omega,by omega,by omega,hp⟩

end Erdos195.Rotor
