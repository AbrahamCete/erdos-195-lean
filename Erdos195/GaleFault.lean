import Erdos195.GaleBracket

/-! # Shortening a mixed opposite-parity pair without changing its phase -/

namespace Erdos195.Gale

/-- An opposite-parity comparison across the cut, recorded by its stripe. -/
structure Fault (p : Ranking) (T : ℕ) (v a b : ℤ) : Prop where
  lt : a < b
  odd : a%2 ≠ b%2
  left : stripe p T a = v
  right : stripe p T b = v

variable {p : Ranking} {T : ℕ} {l r v a b d x s m : ℤ}

private theorem lift (w : Field p T l r) (hd : 1 < d) (ho : d%2=1)
    (hs : s=1 ∨ s= -1) (hx : stripe p T x = v)
    (hl : Inside l r x) (hr : Inside l r (x+20*(d*s))) (g : Return p T x (d*s) m) :
    ∃ i j : ℤ, Fault p T v i j ∧ x-20*d ≤ i ∧ j ≤ x+20*d ∧ Debit d (j-i) := by
  have hw : Field (sub p x s) T 0 (20*d) :=
    w.line (by omega) (by simpa) (by rwa [mul_assoc])
  have hg : Return (sub p x s) T 0 d m := by
    have eq : sub (sub p x s) 0 d = sub p x (d*s) := by
      ext k
      simp only [sub,zero_add,mul_assoc]
    simpa only [Return,eq] using g
  obtain ⟨i,j,hi,hj,he,ei,ej,vd⟩ := hw.tighter hd ho hg
  have eq (z : ℤ) (hz : stripe (sub p x s) T z = stripe (sub p x s) T 0) :
      stripe p T (x+z*s) = v := by
    unfold stripe at *
    rw [paint.sub,paint.sub,zero_mul,add_zero] at hz
    rcases hs with rfl|rfl <;> simp only [mul_one,mul_neg_one] at * <;> omega
  have ee := eq i ei
  have ff := eq j ej
  unfold Inside at hi hj
  let u := x+i*s
  let t := x+j*s
  have hm : |t-u|=|j-i| ∧ u%2≠t%2 ∧ x-20*d≤u ∧ x-20*d≤t ∧ u≤x+20*d ∧ t≤x+20*d := by
    unfold t u
    constructor
    · rw [show x+j*s-(x+i*s)=(j-i)*s by ring,abs_mul]
      rcases hs with rfl|rfl <;> simp
    · rcases hs with rfl|rfl <;> simp only [mul_one,mul_neg_one] <;> omega
  rw [←hm.1] at vd
  rcases le_total u t with e|e
  · rw [abs_of_nonneg (by omega)] at vd
    exact ⟨u,t,⟨by omega,hm.2.1,ee,ff⟩,by omega,by omega,vd⟩
  rw [abs_of_nonpos (by omega),neg_sub] at vd
  exact ⟨t,u,⟨by omega,by omega,ff,ee⟩,by omega,by omega,vd⟩

theorem Field.shorten (w : Field p T l r) (h : Fault p T v a b)
    (hd : 1 < b-a) (lo : l ≤ a-20*(b-a)) (hi : b+20*(b-a) ≤ r) :
    ∃ i j : ℤ, Fault p T v i j ∧ a-20*(b-a) ≤ i ∧ j ≤ b+20*(b-a) ∧
      Debit (b-a) (j-i) := by
  let d := b-a
  have ho : d%2=1 := by have := h.odd;unfold d;omega
  have e : a+d=b := by unfold d;omega
  have eq := (stripe_eq h.odd).mp (h.left.trans h.right.symm)
  have he : paint p T a ≠ paint p T (a+d) := by rwa [e]
  have hl : Inside l r (a+(-19)*d) := by unfold Inside;omega
  have hr : Inside l r (a+20*d) := by unfold Inside;omega
  rcases w.cliff (by omega : d ≠ 0) hl hr he with f|f
  · obtain ⟨m,hm⟩ := w.returning (by omega : d ≠ 0) (by unfold Inside;omega) hr he f
    obtain ⟨i,j,g,u,z,v'⟩ := lift w hd ho (Or.inl rfl) h.left
      (by unfold Inside;omega) (by unfold Inside;omega) (m := m) (by rwa [mul_one])
    exact ⟨i,j,g,u,by omega,v'⟩
  · rw [e] at f
    have hb : paint p T b ≠ paint p T (b+ -d) := by rwa [show b+ -d=a by omega,ne_comm]
    obtain ⟨m,hm⟩ := w.returning (by omega : -d ≠ 0) (by unfold Inside;omega)
      (by unfold Inside;omega) hb f
    obtain ⟨i,j,g,u,z,v'⟩ := lift w hd ho (Or.inr rfl) h.right
      (by unfold Inside;omega) (by unfold Inside;omega) (m := m) (by rwa [mul_neg_one])
    exact ⟨i,j,g,by omega,z,v'⟩

end Erdos195.Gale
