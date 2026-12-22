import Erdos195.YardSlide

/-! # A missing upper-three inversion cannot coexist with the quiet anchors -/

namespace Erdos195.Yard
open Erdos195.Helm Erdos195.Spar Erdos195.RayMerge

variable {A : Ray} {K T : ℕ}

theorem Open.lock (g : Open K T A) (p : 0 < K) (a : Function.Injective A)
    (q : Moor A) : False := by
  obtain ⟨L,u⟩ := q.fixed 0
  obtain ⟨V,v⟩ := q.fixed 1
  obtain ⟨W,w⟩ := q.fixed 2
  obtain ⟨C,c,h⟩ := q.cheap
  let M := 32*K+T+C+L+V+W+8
  have high : 32*K+T+C+L+V+W+8 ≤ M := le_rfl
  have d : Drift M (Lift A) := by
    constructor
    · intro t e ht he b
      have fix : Rest A e (L+V+W) := by
        interval_cases e
        · exact u.mono (by omega)
        · exact v.mono (by omega)
        · exact w.mono (by omega)
      exact g.slide p u (by omega) fix (by omega) (by
        have := Nat.mul_le_mul_left (8*K) (show e+1≤3 by omega)
        omega) b
    intro N
    obtain ⟨e,z,r⟩ := h N
    refine ⟨e,z,?_⟩
    intro t pay b
    rw [mul_add,mul_one] at pay
    have := Nat.mul_le_mul_right e high
    have cost : 8*K*e+C*e+e ≤ M*e := by
      rw [show 8*K*e+C*e+e=(8*K+C+1)*e by ring]
      gcongr;omega
    exact g.slide p u (by omega) r (by omega) (by rw [mul_add,mul_one];omega) b
  refine crash d (by omega) a (g.radius p) (by omega) ?_
  intro t ht b
  exact lt_of_le_of_ne (fall u (by omega) b) (a.ne (by omega))

/-- If every fixed anchor eventually falls quiet, and the cone is ordered,
then *every sufficiently distant* even target receives an outward threat
at more than any prescribed relative price. -/
theorem Open.overrun (g : Open K T A) (p : 0 < K) (a : Function.Injective A)
    (h : ∀ e : ℕ, ∃ L, Rest A e L) (C : ℕ) (c : 0 < C) :
    ∃ N, ∀ e : ℕ, N ≤ e → ∃ x : ℕ, C*e ≤ x ∧ Threat (fun i j => A i < A j) x (1+2*e) := by
  by_contra! no
  apply g.lock p a
  exact ⟨h,C,c,fun N => by
    obtain ⟨e,h,v⟩ := no N
    exact ⟨e,h,v⟩⟩

end Erdos195.Yard
