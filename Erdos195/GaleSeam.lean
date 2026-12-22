import Erdos195.GaleRadial

/-! # A mixed pair has a nearby return along its own line -/

namespace Erdos195.Gale
open Finset Erdos195.Span

def Flat (p : Ranking) (T : ℕ) (x d : ℤ) :=
  ∀ i : ℤ, 1 ≤ i → i ≤ 20 → paint p T x ≠ paint p T (x+i*d)

/-- A color returns after m steps, and not earlier. -/
def Return (p : Ranking) (T : ℕ) (x d m : ℤ) :=
  2 ≤ m ∧ m ≤ 20 ∧ m%2=0 ∧ Gap (sub p x d) T 0 m

variable {p : Ranking} {T : ℕ} {l r x d : ℤ}

private theorem crash (w : Field p T l r) (hd : d ≠ 0)
    (hi : ∀ i : ℤ, -19 ≤ i → i ≤ 20 → Inside l r (x+i*d))
    (h : paint p T x = 1) (u : Flat p T x d) (v : Flat p T (x+d) (-d)) : False := by
  let f := fun i : ℤ => x+d+i*(-d)
  have fne : Function.Injective f := by
    intro i j e
    exact mul_right_cancel₀ (neg_ne_zero.mpr hd) (add_left_cancel e)
  have lo (i : ℤ) (a : 1 ≤ i) (b : i ≤ 20) : Inside l r (f i) := by
    rw [show f i=x+(1-i)*d by unfold f;ring]
    exact hi _ (by omega) (by omega)
  have hb : paint p T (x+d) = 0 := by
    have hh := u 1 (by decide) (by decide)
    rw [one_mul] at hh
    have := paint.bit p T (x+d)
    omega
  apply twenty (fun i => p (f i)) (w.inj.comp fne)
  · intro a b ha hab hb'
    show p (f a) < p (f b)
    apply lt_of_le_of_ne (le_of_not_gt ?_) (w.inj.ne (fne.ne (by omega)))
    intro e
    let j := b-2*a+1
    have hj : 1 ≤ j ∧ j ≤ 20 := by unfold j;omega
    have hh := u j hj.1 hj.2
    have hf := v a ha (by omega)
    have hg := v b (by omega) hb'
    change paint p T (x+d) ≠ paint p T (f a) at hf
    change paint p T (x+d) ≠ paint p T (f b) at hg
    have hl : p (f a) < p (x+j*d) := by
      rw [h] at hh
      rw [hb] at hf
      unfold paint at hh hf
      split_ifs at * <;> omega
    have he := w.same _ _ _ (lo b (by omega) hb') (lo a ha (by omega))
      (hi j (by omega) hj.2) (by unfold f j;ring) e hl
    have := paint.bit p T (f b)
    omega
  intro a b c e ha hab f₀ g₀ hu
  apply w.free _ _ _ _ (lo a ha (by omega)) (lo b (by omega) (by omega))
    (lo c (by omega) (by omega)) (lo e (by omega) hu)
  · unfold f;rw [show c=2*b-a by omega];ring
  · unfold f;rw [show e=2*c-b by omega];ring

theorem Field.cliff (w : Field p T l r) (hd : d ≠ 0)
    (hl : Inside l r (x+(-19)*d)) (hr : Inside l r (x+20*d))
    (h : paint p T x ≠ paint p T (x+d)) :
    ¬Flat p T x d ∨ ¬Flat p T (x+d) (-d) := by
  by_contra! hbad
  have hh (i : ℤ) (hi : -19 ≤ i) (hu : i ≤ 20) : Inside l r (x+i*d) :=
    hl.line hr i ⟨hi,hu⟩
  rcases paint.bit p T x with e|e
  · have := paint.bit p T (x+d)
    refine crash w (x := x+d) (neg_ne_zero.mpr hd) ?_ (by omega) hbad.2 ?_
    · intro i hi hu
      rw [show x+d+i*(-d)=x+(1-i)*d by ring]
      exact hh _ (by omega) (by omega)
    · simpa only [add_neg_cancel_right,neg_neg] using hbad.1
  exact crash w hd hh e hbad.1 hbad.2

theorem Field.returning (w : Field p T l r) (hd : d ≠ 0)
    (hl : Inside l r x) (hr : Inside l r (x+20*d))
    (h : paint p T x ≠ paint p T (x+d)) (g : ¬Flat p T x d) :
    ∃ m, Return p T x d m := by
  classical
  unfold Flat at g
  push Not at g
  let A := (Icc 1 (20:ℤ)).filter fun i => paint p T x = paint p T (x+i*d)
  have ne : A.Nonempty := by
    obtain ⟨i,a,b,c⟩ := g
    exact ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩,c⟩⟩
  let m := A.min' ne
  obtain ⟨ha,eq⟩ := mem_filter.mp (show m ∈ A from min'_mem A ne)
  obtain ⟨hm,hu⟩ := mem_Icc.mp ha
  have lo : 2 ≤ m := by
    by_contra! e
    rw [show m=1 by omega,one_mul] at eq
    exact h eq
  have gap : Gap (sub p x d) T 0 m := by
    refine ⟨by omega,by simpa only [paint.sub,zero_mul,add_zero] using eq,?_⟩
    intro i hi hi'
    rw [paint.sub,paint.sub,zero_mul,add_zero]
    intro e
    exact (not_lt_of_ge (min'_le A i (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,by omega⟩,e⟩))) hi'
  have fw := w.line (u := 0) hd (by simpa) hr
  have ht := fw.dyadic (by unfold Inside;omega) (by unfold Inside;omega) gap
  rw [sub_zero] at ht
  exact ⟨m,lo,hu,dy_even ht lo,gap⟩

end Erdos195.Gale
