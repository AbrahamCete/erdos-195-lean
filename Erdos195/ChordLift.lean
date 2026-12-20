import Erdos195.ChordHop

/-!
# Doubly exponential reach in the number of stable levels

Charge the parent at most half the available band margin. Squaring
the slack factor before descending one level makes the remaining
required number of levels doubly logarithmic in the desired reach.
-/

namespace Erdos195.Chord

variable {p : Ranking} {L U D d G Q B H : ℤ}

private theorem budget (h : Flat p L U D) (hp : Function.Injective p)
    (h4 : Guard p L U D) (hd : 0 < d) (pd : Dyadic d) (he : 2*d ≤ D)
    (hg : 1 ≤ G) (hb : 2 ≤ B) (hq : 1 ≤ Q) (hc : G ≤ 8*B*Q)
    (h₀ : 0 ≤ H) (h₁ : H ≤ 64*d*G*B)
    (child : Across p (L+H) (U-H) (2*d) Q) :
    Across p (L+128*d*G*B) (U-128*d*G*B) d G := by
  let n := (16*B).toNat
  have hn : (n:ℤ) = 16*B := Int.toNat_of_nonneg (by omega)
  have ht : 3*d*G*n + H ≤ 128*d*G*B := by
    rw [hn]
    have := mul_nonneg (show 0 ≤ d*G by positivity) (show 0 ≤ B by omega)
    linarith
  have hf : Flat p (L+H) (U-H) D :=
    fun x t hx => h _ _ (hx.shrink (by omega) (by omega))
  intro x y z hx hy hr ho hu hs
  rcases hx with ⟨_,_⟩
  rcases hy with ⟨_,_⟩
  have free : Guard p (L+H) (U-H) D := h4.restrict (by omega) (by omega) le_rfl
  apply sweep hf hp free hd pd he hg hq child n x y z ⟨by omega,by omega⟩
    ⟨by omega,by omega⟩ hr ho hu _ hs
  rw [hn,show 16*B*Q = 2*(8*B*Q) by ring]
  omega

private theorem shallow (h : Flat p L U D) (hp : Function.Injective p)
    (h4 : Guard p L U D) (hd : 0 < d) (pd : Dyadic d) (he : 2*d ≤ D)
    (hg : 1 ≤ G) (hb : 2 ≤ B) (hc : G ≤ 8*B) :
    Across p (L+128*d*G*B) (U-128*d*G*B) d G := by
  refine budget (H := 0) (Q := 1) h hp h4 hd pd he hg hb le_rfl (by omega)
    le_rfl (by positivity) ?_
  simpa only [add_zero,sub_zero] using h.unit hp (by omega : 0 < 2*d) pd.twice he

theorem amplify (hp : Function.Injective p) (n : ℕ)
    (h4 : Guard p L U (2*d*2^n)) (h : Flat p L U (2*d*2^n)) (hd : 0 < d) (pd : Dyadic d)
    (hg : 1 ≤ G) (hb : 2 ≤ B) (hu : G ≤ B^(2^n)) :
    Across p (L+128*d*G*B) (U-128*d*G*B) d G := by
  induction n generalizing d G B with
  | zero =>
    simp only [pow_zero,mul_one,pow_one] at h h4 hu
    exact shallow h hp h4 hd pd le_rfl hg hb (by omega)
  | succ n ih =>
    have he : 2*d ≤ 2*d*2^(n+1) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by decide : (1:ℤ) ≤ 2))
    by_cases hm : G ≤ 8*B
    · exact shallow h hp h4 hd pd he hg hb hm
    let Q := G/(4*B)
    have hq : 1 ≤ Q := (Int.le_ediv_iff_mul_le (by omega : 0 < 4*B)).mpr (by omega)
    have hq' : Q*(4*B) ≤ G := Int.ediv_mul_le _ (by omega : 4*B ≠ 0)
    have hc : G ≤ 8*B*Q := by
      have hh : G < (Q+1)*(4*B) := (Int.ediv_lt_iff_lt_mul
        (by omega : 0 < 4*B)).mp (by unfold Q; omega)
      have := mul_le_mul_of_nonneg_right (show Q+1 ≤ 2*Q by omega)
        (show 0 ≤ 4*B by omega)
      linarith
    have hu' : Q ≤ (B^2)^(2^n) := by
      rw [← pow_mul,← pow_succ']
      exact le_trans (le_mul_of_one_le_right (by omega : 0 ≤ Q)
        (show 1 ≤ 4*B by omega)) (hq'.trans hu)
    have ee : 2*(2*d)*2^n = 2*d*2^(n+1) := by ring
    have child := ih (d := 2*d) (by rw [ee]; exact h4) (by rw [ee]; exact h)
      (by omega) pd.twice hq (by nlinarith) hu'
    refine budget h hp h4 hd pd he hg hb hq hc (by positivity) ?_ child
    have := mul_le_mul_of_nonneg_left hq' (show 0 ≤ 64*d*B by positivity)
    linarith

end Erdos195.Chord
