import Erdos195.SpanTrunk

/-! # Charging jumps to a straight-line budget -/

namespace Erdos195.Span
open Finset

abbrev Q : ℤ := 1099511627776
abbrev R : ℤ := 1099511627775

def Bound (p : Clock) (m n L V : ℤ) := ∀ i j t, 0 ≤ i → i ≤ j → j ≤ n →
  j-i ≤ L → gain p m i j t ≤ V

def Slope (p : Clock) (m n L V : ℤ) := ∀ i j t, 0 ≤ i → i ≤ j → j ≤ n →
  gain p m i j t * L ≤ (j-i)*V+V*L

variable {p : Clock} {m n L V e k d a b t r : ℤ}

theorem Bound.slope (g : Bound p m n L V) (hl : 0 < L) (hv : 0 < V) :
    Slope p m n L V := by
  intro i j t hi hj hn
  generalize he : (j-i).toNat = l
  induction l using Nat.strong_induction_on generalizing j with
  | h l ih =>
    by_cases h : j-i ≤ L
    · have h₁ := mul_le_mul_of_nonneg_right (g i j t hi hj hn h) hl.le
      have := mul_nonneg (sub_nonneg.mpr hj) hv.le
      omega
    have gh := ih (j-L-i).toNat (by omega) (j-L) (by omega) (by omega) rfl
    have gt := g (j-L) j t (by omega) (by omega) hn (by omega)
    have hc : gain p m i j t ≤ gain p m i (j-L) t + gain p m (j-L) j t :=
      wt_jump _ _ _
    have hb := mul_le_mul_of_nonneg_right (hc.trans (add_le_add_right gt _)) hl.le
    rw [add_mul] at hb
    rw [show (j-L-i)*V = (j-i)*V - V*L by ring] at gh
    omega

theorem Slope.view (g : Slope p m n L V) (v : View m n e k d r a) (hl : 0 < L) :
    Slope (zoom p m d r a) e k L V := by
  intro i j u hi hj hu
  have ha := v.start
  have hb := v.finish
  have h := g (a+i) (a+j) u (by omega) (by omega) (by omega)
  rw [show a+j-(a+i) = j-i by omega] at h
  exact (mul_le_mul_of_nonneg_right (v.limit p i j u) hl.le).trans h

theorem Slope.fit (g : Slope p m n L V) {i j : ℤ}
    (hl : 0 < L) (hv : 0 < V) (ha : 0 ≤ a) (hab : b-a ≤ Q*L) (hb : b ≤ n)
    (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ b)
    (h : R*V < gain p m a b t) (hm : gain p m i j t ≤ e) :
    (j-i)*V ≤ e*L + 3*(V*L) := by
  have h₁ := g a i t ha hi (by omega)
  have h₂ := g j b t (by omega) hj hb
  have h₃ : gain p m a b t ≤ gain p m a i t + gain p m i b t := wt_jump _ _ _
  have h₄ : gain p m i b t ≤ gain p m i j t + gain p m j b t := wt_jump _ _ _
  have hx := mul_lt_mul_of_pos_right (show R*V < gain p m a i t + e + gain p m j b t by omega) hl
  have hy := mul_le_mul_of_nonneg_right hab hv.le
  rw [add_mul,add_mul,mul_assoc R] at hx
  rw [mul_assoc Q,mul_comm L V] at hy
  rw [show (b-a)*V = (i-a)*V+(j-i)*V+(b-j)*V by ring] at hy
  unfold Q at hy; unfold R at hx
  omega

theorem View.ends (v : View m n e k d r a)
    (h₁ : ∀ x ∈ cell m d r, x ∉ early p m a t)
    (h₂ : ∀ x ∈ cell m d r, x ∈ early p m (a+k) t) :
    wt (early (zoom p m d r a) e 0 t) = 0 ∧ wt (early (zoom p m d r a) e k t) = e := by
  constructor
  · have hh : early (zoom p m d r a) e 0 t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hl,hu⟩ := mem_early.mp hx
      have hc := cell_map v.pitch.pos v.low v.high v.scale hl
      rw [zoom_eq p v.scale,add_zero] at hu
      exact h₁ _ hc (mem_early.mpr ⟨cell_sub _ _ _ hc,hu⟩)
    rw [hh,wt_empty]
  · have hh : row e ⊆ early (zoom p m d r a) e k t := by
      intro x hx
      apply mem_early.mpr
      refine ⟨hx,?_⟩
      rw [zoom_eq p v.scale]
      exact (mem_early.mp (h₂ _ (cell_map v.pitch.pos v.low v.high v.scale hx))).2
    rw [Subset.antisymm (early_sub _ _ _ _) hh,wt_row v.width.pos.le]

end Erdos195.Span
