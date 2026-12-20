import Erdos195.SieveActive

/-!
# Provisional levels: old representatives and the central pair

A surviving split at a provisional level k has its two middle points
on opposite rays. Neither can be small relative to 2^k.
-/

namespace Erdos195.Sieve

open Ray

variable {i k : ℕ} {a b x : ℤ}

theorem Row.tall (R : Row) (hk : R.L ≤ k) :
    2*(R.M:ℤ)+R.L < 2^k := by
  have h := Nat.lt_two_pow_self (n := R.L-1)
  have he : 2^R.L = 2^(R.L-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by
    have := R.deep
    omega)]
  have hs : 2*R.M+R.L < 2^R.L := by have := R.deep; omega
  exact_mod_cast hs.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)

theorem low_bit (e : Preference) (hx : 0 ≤ x) (hu : x < 2^k) :
    key e x k = decide ((0:ℤ) ≠ e k x % 2) := by
  rw [key,Int.ediv_eq_zero_of_lt hx hu,Int.emod_eq_of_lt hx hu]
  rfl

theorem upper_bit (e : Preference) (hx : x < 0) (hu : -x ≤ 2^k) :
    key e x k = decide ((1:ℤ) ≠ e k (x+2^k) % 2) := by
  have h := Int.ediv_eq_neg_one_of_neg_of_le hx hu
  have he := Int.emod_add_mul_ediv x (2^k)
  rw [h,mul_neg_one] at he
  rw [key,h,show x%2^k = x+2^k by omega]
  rfl

namespace Road

variable (p : Road)

theorem marked (hk : (p.R i).L ≤ k) (hx : p.stage x < i) : key (p.q i) x k = false := by
  have hm := p.old hx
  have hh := (p.R i).tall hk
  have hp := (p.before _ _).mpr hx
  rcases le_or_gt 0 x with hn | hn
  · have ho : x-2^k ∉ p.past i := fun hz => by
      have := p.old ((p.before _ _).mp hz)
      omega
    rw [low_bit _ hn (by omega),p.high hk]
    unfold fresh
    split <;> simp
  · have ho : x+2^k ∉ p.past i := fun hz => by
      have := p.old ((p.before _ _).mp hz)
      omega
    rw [upper_bit _ hn (by omega),p.high hk]
    unfold fresh
    split
    · simp [hp]
    · simp

theorem near_slow (hk : (p.R i).L ≤ k) (hx : p.stage x = i)
    (hs : key (p.q i) x k = true) : 2^k ≤ (x.natAbs:ℤ)+(p.R i).M := by
  have hf := p.side hx
  by_contra! h
  by_cases hi : i%2 = 0
  · have hp : 0 ≤ x := by simpa [Face,hi] using hf
    have ho : x-2^k ∉ p.past i := fun hz => by
      have := p.old ((p.before _ _).mp hz)
      omega
    rw [low_bit _ hp (by omega),p.high hk] at hs
    simp [fresh,hi,ho] at hs
  · have hp : x ≤ 0 := by simpa [Face,hi] using hf
    have hn : x < 0 := by
      rcases lt_or_eq_of_le hp with ht | ht
      · exact ht
      · subst x
        rw [p.axis] at hx
        rw [← hx] at hi
        contradiction
    have ho : x+2^k ∉ p.past i := fun hz => by
      have := p.old ((p.before _ _).mp hz)
      omega
    rw [upper_bit _ hn (by omega),p.high hk] at hs
    simp [fresh,hi,ho] at hs

theorem far_fast (hk : (p.R i).L ≤ k) (hx : i ≤ p.stage x) (hf : ¬Face i x)
    (hs : key (p.q i) x k = false) : 2^k ≤ (x.natAbs:ℤ) := by
  have ho : x ∉ p.past i := fun hz => (not_lt.mpr hx) ((p.before _ _).mp hz)
  by_contra! h
  by_cases hi : i%2 = 0
  · have hn : x < 0 := by simpa [Face,hi] using hf
    rw [upper_bit _ hn (by omega),p.high hk] at hs
    simp [fresh,hi,ho] at hs
  · have hp : 0 < x := by simpa [Face,hi] using hf
    rw [low_bit _ hp.le (by omega),p.high hk] at hs
    simp [fresh,hi,ho] at hs

theorem selected (s : Split k a b) (hk : (p.R i).L ≤ k)
    (hb : p.stage b = i) (hab : p.pos a < p.pos b) : code (p.q i) a < code (p.q i) b := by
  have ha : p.stage a ≤ i := (p.deck.mono hab).trans hb.le
  rcases lt_or_eq_of_le ha with ht | ht
  · exact (code_cases s.ne _).resolve_right (fun h => by
      have he := bit_slow s.symm h
      rw [p.marked hk ht] at he
      contradiction)
  · exact p.deck.sorted hab ht hb

end Road
end Erdos195.Sieve
