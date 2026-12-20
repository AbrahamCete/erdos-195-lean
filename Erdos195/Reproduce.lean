import Erdos195.EnvelopeCertificate

/-! # Iterating the local obstruction

An interval of 21 covered points forces a translated dyadic copy of
that same interval with strictly larger step. Thus the original support
has unbounded diameter. No growth or regularity hypotheses on the ranks
are used.
-/

namespace Erdos195.Envelope

variable {S : ℤ → Prop} {e : Preference}

theorem Rule.turn {a b : ℤ} (h : Rule 21 S (20-b) (20-a)) :
    Rule 21 (fun x => S (20-x)) a b := by
  refine ⟨fun ha hab hb => h.2.1 (by omega) (by omega) hb,
    fun hab hb ha => h.1 (by omega) (by omega) ha, ?_⟩
  intro hc hd ha hb
  have hh := h.2.2 (by omega) (by omega) hb ha
  rw [show 2*(20-a)-(20-b) = 20-(2*a-b) by omega,
      show 2*(20-b)-(20-a) = 20-(2*b-a) by omega] at hh
  exact hh.symm

theorem Laws.turn (h : Laws 21 S e) :
    Laws 21 (fun x => S (20-x)) (fun k r => 1-e k (if k = 0 then -r else 20-r)) := by
  intro k r i j hd he
  apply Rule.turn
  by_cases hk : k = 0
  · subst k
    simp only [↓reduceIte] at he
    rw [show (20:ℤ)-(2^0*j+r) = 2^0*(20-j)+(-r) by ring,
        show (20:ℤ)-(2^0*i+r) = 2^0*(20-i)+(-r) by ring]
    exact h 0 (-r) (20-j) (20-i) (by omega) (by omega)
  simp only [hk, ↓reduceIte] at he
  rw [show (20:ℤ)-(2^k*j+r) = 2^k*(-j)+(20-r) by ring,
      show (20:ℤ)-(2^k*i+r) = 2^k*(-i)+(20-r) by ring]
  exact h k (20-r) (-j) (-i) (by omega) (by omega)

theorem Proper.turn {k : ℕ} {r : ℤ} (h : Proper k r) :
    Proper k (20-2^k*20-r) := by
  unfold Proper at *
  omega

/-- At least one denser dyadic projection. Its offset ensures that
points outside [0,20] in new coordinates were outside in old ones too. -/
theorem reproduce (hf : Full 21 S) (h : Laws 21 S e) :
    ∃ k r, Proper k r ∧ Full 21 (fun x => S (2^k*x+r)) := by
  by_contra! hthin
  by_cases hodd : e 0 0 % 2 = 1
  · exact impossible ⟨S, e, hf, h, hodd, hthin⟩
  apply impossible ⟨fun x => S (20-x), _, fun x hx hx' => hf _ (by omega) (by omega),
    h.turn, ?_, ?_⟩
  · simp only [↓reduceIte, neg_zero]
    omega
  · intro k r hp hc
    apply hthin k _ hp.turn
    intro x hx hx'
    have hh := hc (20-x) (by omega) (by omega)
    change S (20-(2^k*(20-x)+r)) at hh
    rw [show 20-(2^k*(20-x)+r) = 2^k*x+(20-2^k*20-r) by ring] at hh
    exact hh

theorem Laws.project (h : Laws 21 S e) {k : ℕ} {r : ℤ} (hp : Proper k r) :
    Laws 21 (fun x => S (2^k*x+r)) (fun t u => e (k+t) (2^k*u+r)) := by
  have hp₀ : (0:ℤ) < 2^k := by positivity
  have pos {x : ℤ} (hx : 21 ≤ x) : 21 ≤ 2^k*x+r :=
    hp.2.2.trans (add_le_add_left (mul_le_mul_of_nonneg_left hx hp₀.le) _)
  have neg {x : ℤ} (hx : x < 0) : 2^k*x+r < 0 := by
    have hh := mul_le_mul_of_nonneg_left (show x ≤ -1 by omega) hp₀.le
    rw [mul_neg_one] at hh
    have := hp.2.1
    omega
  intro t u i j hd he
  have hh := h (k+t) (2^k*u+r) i j hd he
  rw [show (2:ℤ)^(k+t)*i+(2^k*u+r) = 2^k*(2^t*i+u)+r by ring,
      show (2:ℤ)^(k+t)*j+(2^k*u+r) = 2^k*(2^t*j+u)+r by ring] at hh
  generalize 2^t*i+u = a, 2^t*j+u = b at *
  have mono {x y : ℤ} (hxy : x < y) : 2^k*x+r < 2^k*y+r :=
    add_lt_add_left (mul_lt_mul_of_pos_left hxy hp₀) _
  refine ⟨fun ha hab => hh.1 (pos ha) (mono hab),
    fun hab hb => hh.2.1 (mono hab) (neg hb), ?_⟩
  have hm := hh.2.2
  rw [show 2*((2:ℤ)^k*b+r)-(2^k*a+r) = 2^k*(2*b-a)+r by ring,
      show 2*((2:ℤ)^k*a+r)-(2^k*b+r) = 2^k*(2*a-b)+r by ring] at hm
  exact fun hc hd => hm (pos hc) (neg hd)

/-- No upper cap on the diameter can coexist with the three elementary
outside-interval conditions and width 21. -/
theorem spreads (hf : Full 21 S) (h : Laws 21 S e) (n : ℕ) :
    ∃ x y, S x ∧ S y ∧ (n:ℤ) < y-x := by
  induction n generalizing S e with
  | zero => exact ⟨0,20,hf _ (by decide) (by decide),hf _ (by decide) (by decide),by decide⟩
  | succ n ih =>
    obtain ⟨k,r,hp,hc⟩ := reproduce hf h
    obtain ⟨x,y,hx,hy,hxy⟩ := ih hc (h.project hp)
    refine ⟨2^k*x+r,2^k*y+r,hx,hy,?_⟩
    rw [show (2:ℤ)^k*y+r-(2^k*x+r) = 2^k*(y-x) by ring]
    have h₀ : (1:ℤ) < 2^k := one_lt_pow₀ (by decide) hp.1.ne'
    have := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ 2^k by omega)
      (show 0 ≤ y-x by omega)
    omega

end Erdos195.Envelope
