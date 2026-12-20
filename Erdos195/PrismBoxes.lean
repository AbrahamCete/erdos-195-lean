import Erdos195.PrismArc

/-! # Simultaneous integer approximation by equal boxes in each coordinate -/

namespace Erdos195.Prism

private def box {m : ℤ} {B : ℕ} (hm : 0 < m) (hB : 0 < B) (x : ℤ) : Fin B :=
  ⟨(x % (B*m) / m).toNat, by
    have hg : (0 : ℤ) < B := by exact_mod_cast hB
    have := Int.ediv_lt_of_lt_mul hm (Int.emod_lt_of_pos x (show 0 < B*m from mul_pos hg hm))
    omega⟩

private theorem close {m : ℤ} {B : ℕ} (hm : 0 < m) (hB : 0 < B) {x y : ℤ} (h : box hm hB x = box hm hB y) :
    ∃ k : ℤ, |x-y-B*m*k| < m := by
  have hg : (0 : ℤ) < B := by exact_mod_cast hB
  have hD := mul_pos hg hm
  let r := x % (B*m)
  let s := y % (B*m)
  have he : r / m = s / m := by
    have hh : (r/m).toNat = (s/m).toNat := congrArg Fin.val h
    have := Int.ediv_nonneg (show 0 ≤ r from Int.emod_nonneg _ (by omega)) hm.le
    have := Int.ediv_nonneg (show 0 ≤ s from Int.emod_nonneg _ (by omega)) hm.le
    omega
  have ha := Int.emod_add_mul_ediv r m
  have hb := Int.emod_add_mul_ediv s m
  rw [he] at ha
  have := Int.emod_nonneg r hm.ne'
  have := Int.emod_lt_of_pos r hm
  have := Int.emod_nonneg s hm.ne'
  have := Int.emod_lt_of_pos s hm
  have hu : |r-s| < m := abs_lt.mpr ⟨by omega,by omega⟩
  have hx : r + B*m*(x/(B*m)) = x := Int.emod_add_mul_ediv _ _
  have hy : s + B*m*(y/(B*m)) = y := Int.emod_add_mul_ediv _ _
  refine ⟨x/(B*m)-y/(B*m), ?_⟩
  rw [mul_sub, show x-y-(B*m*(x/(B*m))-B*m*(y/(B*m))) = r-s by omega]
  exact hu

theorem collide {α : Type} [Fintype α] (n : ℕ) (hn : Fintype.card α ≤ n)
    (F : ℕ → α) : ∃ i j : ℕ, j < i ∧ i ≤ n ∧ F i = F j := by
  by_contra fail
  have inj : Function.Injective (fun i : Fin (n+1) => F i.val) := by
    intro x y he
    rcases lt_trichotomy x.val y.val with h | h | h
    · exact (fail ⟨_,_,h, Nat.le_of_lt_succ y.isLt, he.symm⟩).elim
    · exact Fin.ext h
    exact (fail ⟨_,_,h, Nat.le_of_lt_succ x.isLt, he⟩).elim
  have := (Fintype.card_le_of_injective _ inj).trans hn
  rw [Fintype.card_fin] at this
  omega

/-- There is a common multiplier, not one multiplier per point. -/
theorem mesh (E : Finset ℕ) {m : ℤ} {B : ℕ}
    (hm : 0 < m) (hB : 0 < B) (s : ℤ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ B ^ E.card ∧ ∀ u ∈ E, ∃ k : ℤ, |s * angle q u - B*m*k| < m := by
  let F (i : ℕ) (u : E) := box hm hB (s * angle i u.val)
  have hn : Fintype.card (↥E → Fin B) ≤ B ^ E.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨i,j,hij,hi,hf⟩ := collide _ hn F
  refine ⟨i-j,by omega,by omega,fun u hu => ?_⟩
  have he : angle (i-j) u = angle i u - angle j u := by
    unfold angle
    rw [Nat.cast_sub hij.le, sub_mul]
  rw [he, mul_sub]
  exact close hm hB (congrFun hf ⟨u,hu⟩)

theorem approximate (E : Finset ℕ) {m : ℤ} (hm : 0 < m) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 4 ^ E.card ∧ ∀ u ∈ E, Near m (angle q u) := by
  simpa only [one_mul, Nat.cast_ofNat, Near] using mesh E hm (by decide : 0 < 4) 1

end Erdos195.Prism
