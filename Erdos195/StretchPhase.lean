import Erdos195.LeftPhase

/-!
# Reflection and dilation at a preferred point

Once the left phase is fixed, a triple with an odd step can only
start on that bit. At a point of that bit the comparisons at both
opposite locations agree, and tripling the distance preserves them.
-/

namespace Erdos195.Directional

variable {R : RelationZ} {j x d : ℤ}

private theorem back (h : Directional R) (hd : 0 < d) (hj : Jump R x d)
    (n : ℕ) : R (x-2*(n:ℤ)*d) (x-2*(n:ℤ)*d+d) := by
  induction n with
  | zero => simpa using hj.1
  | succ n ih =>
    let a := x-2*(n:ℤ)*d-d
    have hu : a < x := by
      have : 0 ≤ 2*(n:ℤ)*d := by positivity
      unfold a
      omega
    have hn : ¬R a (a+d) := by
      intro ht
      have hj' : Jump R a d := by
        refine ⟨ht,?_⟩
        rw [show a+d = x-2*(n:ℤ)*d by unfold a; ring,
          show a+2*d = x-2*(n:ℤ)*d+d by unfold a; ring]
        exact ih
      exact hu.ne (h.one_jump hd ⟨2*(n:ℤ)+1,by unfold a; ring⟩ hj' hj)
    have he := h.either (a-d) hd
    rw [show a-d+d = a by omega, show a-d+2*d = a+d by omega] at he
    rw [show x-2*((n+1:ℕ):ℤ)*d = a-d by unfold a; push_cast; ring,sub_add_cancel]
    exact he.resolve_right hn

theorem jump_bit (h : Directional R) (hp : Phase R j)
    (hd : 0 < d) (ho : d%2 = 1) (hj : Jump R x d) : x%2 = j := by
  obtain ⟨B,hB⟩ := hp.2.2 _ hd ho
  let n := (x-B).toNat
  have hn : x-2*(n:ℤ)*d ≤ B := by
    have hc : (n:ℤ) ≤ n*d := by
      simpa using mul_le_mul_of_nonneg_left (show 1 ≤ d from hd) (Int.natCast_nonneg n)
    rw [mul_assoc]
    have : x-B ≤ (n:ℤ) := by unfold n; omega
    omega
  have hh := (hB _ hn).mp (h.back hd hj n)
  rw [mul_assoc] at hh
  omega

theorem reflect_edge (h : Directional R) (hp : Phase R j)
    (hx : x%2 = j) (ho : d%2 = 1) : R x (x+d) ↔ R x (x-d) := by
  have aux (t : ℤ) (ht : 0 < t) (ht' : t%2 = 1) :
      R x (x+t) ↔ R x (x-t) := by
    constructor
    · intro hy
      by_contra hn
      have hj : Jump R (x-t) t := by
        unfold Jump
        rw [sub_add_cancel,show x-t+2*t = x+t by omega]
        exact ⟨(h.total (by omega : x ≠ x-t)).resolve_left hn,hy⟩
      have := h.jump_bit hp ht ht' hj
      omega
    · intro hy
      have hz := h.either (x-t) ht
      rw [sub_add_cancel,show x-t+2*t = x+t by omega] at hz
      exact hz.resolve_left (h.asymm hy)
  by_cases hd : 0 < d
  · exact aux d hd ho
  · simpa only [← sub_eq_add_neg, sub_neg_eq_add] using
      (aux (-d) (by omega) (by omega)).symm

theorem triple_edge (h : Directional R) (hp : Phase R j)
    (hx : x%2 = j) (ho : d%2 = 1) : R x (x+3*d) ↔ R x (x+d) := by
  have aux (t : ℤ) (ht : 0 < t) (ht' : t%2 = 1) :
      R x (x+3*t) ↔ R x (x+t) := by
    refine ⟨fun hy => ?_,h.stretch ht⟩
    by_contra hn
    have hr := (h.reflect_edge hp hx (d := 3*t) (by omega)).mp hy
    have hk := (h.total (by omega : x ≠ x-t)).resolve_left
      (mt (h.reflect_edge hp hx ht').mpr hn)
    have hz := h.stretch_left (a := x-t) ht (by simpa using hk)
    rw [show x-t-2*t = x-3*t by omega,sub_add_cancel] at hz
    exact h.asymm hr hz
  by_cases hd : 0 < d
  · exact aux d hd ho
  · rw [h.reflect_edge hp hx (d := 3*d) (by omega), h.reflect_edge hp hx ho]
    simpa only [mul_neg,← sub_eq_add_neg] using aux (-d) (by omega) (by omega)

end Erdos195.Directional
