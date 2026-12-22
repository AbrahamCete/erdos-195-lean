import Erdos195.KeelChart

/-! # Transitive products and the fourth comparison -/

namespace Erdos195.Keel

variable {K a b c d t : ℕ}

theorem Forces.together (h : Forces K a b) (g : Forces K c d) :
    ∃ D : ℕ, 0 < D ∧ ∃ N : ℕ, ∀ {r}, Chart r → Uniform K N r →
      r (a*D) (b*D) ∧ r (c*D) (d*D) := by
  obtain ⟨A,ha,M,f⟩ := h
  obtain ⟨B,hb,N,w⟩ := g
  refine ⟨A*B,by positivity,M*B+N*A,fun v u => ⟨?_,?_⟩⟩
  · rw [←mul_assoc,←mul_assoc]
    exact f (v.zoom hb) (u.zoom hb (by omega))
  rw [mul_comm A B,←mul_assoc,←mul_assoc]
  exact w (v.zoom ha) (u.zoom ha (by omega))

theorem Forces.trans (h : Forces K a b) (g : Forces K b c) : Forces K a c := by
  obtain ⟨D,hd,N,f⟩ := h.together g
  exact ⟨D,hd,N,fun v u => v.trans (f v u).1 (f v u).2⟩

theorem Forces.mul (h : Forces K a b) (g : Forces K c d)
    (hb : 0 < b) (hc : 0 < c) : Forces K (a*c) (b*d) := by
  apply (h.zoom hc).trans
  rw [mul_comm b c,mul_comm b d]
  exact g.zoom hb

theorem Forces.pow (h : Forces K a b) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    Forces K (a^t) (b^t) := by
  induction t,ht using Nat.le_induction with
  | base => simpa
  | succ n _ ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h (by positivity) ha

theorem Forces.reflect (h : Forces K a b) (g : Forces K b c)
    (lo : a < b) (mid : a+c=2*b) (hi : b+d=2*c) : Forces K d c := by
  obtain ⟨D,hd,N,f⟩ := h.together g
  refine ⟨D,hd,N,fun v u => ?_⟩
  obtain ⟨ab,bc⟩ := f v u
  rcases v.total (show d*D ≠ c*D by intro e;have := Nat.eq_of_mul_eq_mul_right hd e;omega)
    with dc | cd
  · exact dc
  exfalso
  exact v.safe (Nat.mul_lt_mul_of_pos_right lo hd)
    (by rw [←add_mul,mid,mul_assoc]) (by rw [←add_mul,hi,mul_assoc]) ab bc cd

end Erdos195.Keel
