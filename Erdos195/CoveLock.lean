import Erdos195.CoveHop

/-! # Linear padding for mixed chords at a single time cut -/

namespace Erdos195.Cove
open Erdos195.Gale Finset

variable {p : Ranking} {T : ℕ} {l r v u a b x y : ℤ}

private theorem walk (w : Field p T l r) {a b : ℤ} (h : Fault p T v a b)
    (lo : l+320*(b-a) ≤ a) (hi : b+320*(b-a) ≤ r) :
    ∃ i : ℤ, l ≤ i ∧ i+1 ≤ r ∧ Tag p T i ∧ stripe p T i = v := by
  have hp := h.lt
  by_cases e : b=a+1
  · subst b
    exact ⟨a,by omega,by omega,(stripe_eq h.odd).mp (h.left.trans h.right.symm),h.left⟩
  obtain ⟨i,j,g,hi',hj',hu⟩ := contract w h (by omega) (by omega) (by omega)
  exact walk w g (by omega) (by omega)
termination_by (b-a).toNat
decreasing_by omega

def Padded (l r x y : ℤ) := l+320*|y-x| ≤ min x y ∧ max x y+320*|y-x| ≤ r

private theorem touch (w : Field p T l r) (h : Padded l r x y)
    (o : x%2 ≠ y%2) (u : paint p T x ≠ paint p T y) :
    ∃ i : ℤ, l ≤ i ∧ i+1 ≤ r ∧ Tag p T i ∧ stripe p T i = stripe p T x := by
  have e := (stripe_eq o).mpr u
  unfold Padded at h
  rcases le_total x y with t|t
  · rw [abs_of_nonneg (by omega : 0 ≤ y-x)] at h
    exact walk w ⟨by omega,o,rfl,e.symm⟩ (by omega) (by omega)
  rw [abs_of_nonpos (by omega : y-x ≤ 0)] at h
  exact walk w ⟨by omega,o.symm,e.symm,rfl⟩ (by omega) (by omega)

theorem lock (w : Field p T l r)
    (e : Padded l r x y) (f : Padded l r a b)
    (ox : x%2 ≠ y%2) (oa : a%2 ≠ b%2)
    (ux : p x < T) (uy : T ≤ p y) (ua : p a < T) (ub : T ≤ p b) :
    x%2 = a%2 := by
  obtain ⟨i,hi,hu,gi,ei⟩ := touch w e ox (by simp [paint,ux,not_lt.mpr uy])
  obtain ⟨j,hj,hv,gj,ej⟩ := touch w f oa (by simp [paint,ua,not_lt.mpr ub])
  have eq : stripe p T i = stripe p T j := by
    rcases le_total i j with h|h
    · exact w.phase hi hv h gi gj
    · exact (w.phase hj hu h gj gi).symm
  have t := ei.symm.trans (eq.trans ej)
  simp [stripe,paint,ux,ua] at t
  omega

end Erdos195.Cove
