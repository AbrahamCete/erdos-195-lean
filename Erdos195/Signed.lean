import Erdos195.EnvelopeSharp

/-!
# Why opposite binary tails cannot be maintained at a cofinal set of cuts

No restriction at all is placed on the order in which the old points
were entered. The downward condition is that a smaller missing point on
a ray must follow a larger old point in that ray's comparison order.
For exposed pairs, only obligations lying entirely on one ray are used.
-/

namespace Erdos195

/-- Raw positive priorities are given by `e`; on negative integers raw
priorities are reversed. Equivalently, on the two nonnegative coordinate
systems x and -x-1, the two preferences are dual. -/
structure SignedCut (p : Ranking) (n : ℕ) (e : Preference) : Prop where
  right : ∀ a b, 0 ≤ a → a < b → p b < n → n ≤ p a → code e b < code e a
  left : ∀ a b, a < b → b < 0 → p a < n → n ≤ p b → code e b < code e a
  tail : ∀ a b, p a < p b → p b < n → n ≤ p (2*b-a) → n ≤ p (3*b-2*a) →
    (0 ≤ 2*b-a → 0 ≤ 3*b-2*a → code e (3*b-2*a) < code e (2*b-a)) ∧
    (2*b-a < 0 → 3*b-2*a < 0 → code e (2*b-a) < code e (3*b-2*a))

namespace SignedCut

variable {p : Ranking} {n : ℕ} {e : Preference}

/-- The two alternatives depend on the *unknown* rank order. -/
theorem fork (h : SignedCut p n e) (hi : Function.Injective p)
    {a b : ℤ} (he : code e a < code e b) (ha : p a < n) (hb : p b < n)
    (hc : 0 ≤ 2*b-a) (hd : 2*a-b < 0) : p (2*b-a) < n ∨ p (2*a-b) < n := by
  obtain ⟨k, hs⟩ := Ray.split_exists
    (show a ≠ b from fun h => ne_of_lt he (congrArg (code e) h))
  have hs₁ := (hs.order_last e).mpr he
  have hs₂ : code e (3*a-2*b) < code e (2*a-b) := by
    rcases Ray.code_cases hs.symm.last.ne e with h' | h'
    · exact (lt_asymm he ((hs.symm.order_last e).mp h')).elim
    · exact h'
  rcases lt_or_gt_of_ne (hi.ne hs.ne) with hor | hor
  · left
    by_contra! hmiss
    have hut : 0 ≤ 3*b-2*a := by omega
    rcases lt_or_ge (p (3*b-2*a)) n with hmem | hout
    · exact lt_asymm hs₁ (h.right _ _ hc (by omega) hmem hmiss)
    · exact lt_asymm hs₁ ((h.tail a b hor hb hmiss hout).1 hc hut)
  · right
    by_contra! hmiss
    have hut : 3*a-2*b < 0 := by omega
    rcases lt_or_ge (p (3*a-2*b)) n with hmem | hout
    · exact lt_asymm hs₂ (h.left _ _ (by omega) hd hmem hmiss)
    · exact lt_asymm hs₂ ((h.tail b a hor ha hmiss hout).2 hd hut)

/-- A covered dyadic progression straddling the cut between -1 and 0
cannot have length 21. This includes the cases where it lies entirely
on one side but its next point in the other direction crosses the cut. -/
theorem obstruction (h : SignedCut p n e) (hi : Function.Injective p)
    (k : ℕ) (r : ℤ) (hr : r < 2^k) (hr' : 0 ≤ 2^k*21+r) :
    ¬ ∀ i : ℤ, 0 ≤ i → i < 21 → p (2^k*i+r) < n := by
  intro hf
  let S := fun x => p (2^k*x+r) < n
  let g := fun t u => bit e (k+t) (2^k*u+r)
  have hk : (0:ℤ) < 2^k := by positivity
  have pos {x : ℤ} (hx : 21 ≤ x) : 0 ≤ 2^k*x+r :=
    hr'.trans (add_le_add_left (mul_le_mul_of_nonneg_left hx hk.le) _)
  have neg {x : ℤ} (hx : x < 0) : 2^k*x+r < 0 := by
    have hh := mul_le_mul_of_nonneg_left (show x ≤ -1 by omega) hk.le
    rw [mul_neg_one] at hh
    omega
  have mono {x y : ℤ} (hxy : x < y) : 2^k*x+r < 2^k*y+r :=
    add_lt_add_left (mul_lt_mul_of_pos_left hxy hk) _
  have hl : Envelope.Laws 21 S g := by
    intro t u i j hd he
    have hbit := bit_cases e (k+t) (2^k*u+r)
    unfold g at he
    have hh := (code_split e (k+t) (2^k*u+r) hd).mpr (by omega)
    rw [show (2:ℤ)^(k+t)*i+(2^k*u+r) = 2^k*(2^t*i+u)+r by ring,
        show (2:ℤ)^(k+t)*j+(2^k*u+r) = 2^k*(2^t*j+u)+r by ring] at hh
    generalize 2^t*i+u = a, 2^t*j+u = b at *
    refine ⟨?_,?_,?_⟩
    · intro ha hab hb
      exact lt_of_not_ge (fun hm => lt_asymm hh (h.right _ _ (pos ha) (mono hab) hb hm))
    · intro hab hb ha
      exact lt_of_not_ge (fun hm => lt_asymm hh (h.left _ _ (mono hab) (neg hb) ha hm))
    · intro hc hd ha hb
      have hw := h.fork hi hh ha hb
      rw [show 2*((2:ℤ)^k*b+r)-(2^k*a+r) = 2^k*(2*b-a)+r by ring,
          show 2*((2:ℤ)^k*a+r)-(2^k*b+r) = 2^k*(2*a-b)+r by ring] at hw
      exact hw (pos hc) (neg hd)
  obtain ⟨B,hB⟩ := radius (zoom_inj hi k r) n
  obtain ⟨x,y,hx,hy,hxy⟩ := Envelope.spreads hf hl (2*B)
  have h₁ := lt_of_not_ge (fun ht => not_le_of_gt hx (hB x ht))
  have h₂ := lt_of_not_ge (fun ht => not_le_of_gt hy (hB y ht))
  omega

end SignedCut

/-- The order-independent barrier already applies to a single ordinary
central interval, without a cap on any outlier elsewhere in the cut. -/
theorem no_signed_cut {p : Ranking} (hi : Function.Injective p) {n : ℕ}
    (hc : ∀ x : ℤ, -10 ≤ x → x ≤ 10 → p x < n) : ¬ ∃ e, SignedCut p n e := by
  rintro ⟨e, h⟩
  apply h.obstruction hi 0 (-10) (by decide) (by decide)
  intro x hx hx'
  simp only [pow_zero, one_mul]
  exact hc _ (by omega) (by omega)

end Erdos195
