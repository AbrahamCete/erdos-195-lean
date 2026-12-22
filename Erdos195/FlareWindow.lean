import Erdos195.FlareSpacing

/-! # The spatial cost of the quadratic relay -/

namespace Erdos195.Flare
open Tide Surge

def lane (p : Ranking) (x d : ℤ) : Ranking := fun i => p (x+d*i)

def toll (d m : ℤ) := 10^18 * (d*d*m)

/-- No short inward triple on the progression through x, from height x/2 on. -/
def Clear (p : Ranking) (x d W : ℤ) : Prop :=
  ∀ i t : ℤ, x ≤ 2*(x+d*i) → 0 < t → d*t * (d*t) ≤ W → ¬ Desc (lane p x d) i t

variable {p : Ranking} {x d m i a : ℤ}

theorem lane_guard (h : Guard p (x+d*i)) (hd : 0 < d) :
    Guard (lane p x d) i := by
  intro b hb h₁ h₂ h₃
  have he := h (x+d*b) (by linarith [mul_lt_mul_of_pos_left hb hd])
  rw [show 2*(x+d*b)-(x+d*i)=x+d*(2*b-i) by ring,
      show 3*(x+d*b)-2*(x+d*i)=x+d*(3*b-2*i) by ring] at he
  exact he h₁ h₂ h₃

theorem Guard.rising (h : Guard p a) (hd : 0 < d) :
    p a < p (a+d) → p (a+d) < p (a+2*d) → p (a+2*d) < p (a+3*d) → False := by
  have hh := h (a+d) (by omega)
  rwa [show 2*(a+d)-a=a+2*d by ring, show 3*(a+d)-2*a=a+3*d by ring] at hh

theorem guards (hf : TailFree p) : ∃ T, 0 ≤ T ∧ ∀ a ≥ T, Guard p a := by
  obtain ⟨T,ht⟩ := hf
  exact ⟨max 0 T,by omega,fun a ha b hb =>
    ht a (3*b-2*a) (by omega) a b ⟨le_rfl,show a ≤ 3*b-2*a by omega⟩
      ⟨show a ≤ 3*b-2*a by omega,le_rfl⟩⟩

private theorem scale (hm : 0 < m) :
    ∃ n : ℕ, m ≤ 2^n*2^n ∧ (2:ℤ)^n*2^n ≤ 4*m := by
  have ht : ∃ n : ℕ, m ≤ 2^n*2^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt m (by decide : (1:ℤ) < 2)
    exact ⟨n,hn.le.trans (le_mul_of_one_le_right (by omega) (by omega))⟩
  let n := Nat.find ht
  refine ⟨n,Nat.find_spec ht,?_⟩
  by_cases hn : n = 0
  · rw [hn,pow_zero];omega
  have hu := Nat.find_min ht (show n-1 < n from Nat.sub_lt (Nat.pos_of_ne_zero hn)
    (by decide : 0 < 1))
  have he : (2:ℤ)^n = 2^(n-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  rw [he]
  linarith

/-- All window tests needed in a tail follow from one spatial budget.
No bounds on ranks or assumptions on earlier turns are required. -/
theorem screen (hp : Function.Injective p) (hd : 0 < d) (hm : 0 < m)
    (hx : 0 < x) (hcost : 4*toll d m ≤ x*x)
    (hg : ∀ a : ℤ, x ≤ 2*a → Guard p a)
    (hc : Clear p x d (toll d m)) :
    ∃ n, m ≤ 2^n*2^n ∧ Run (lane p x d) (-100) n ∧
      ∀ a ≥ -100, Guard (lane p x d) a := by
  obtain ⟨n,hn,hu⟩ := scale hm
  let H : ℤ := 1024*2^n
  have hs : (1:ℤ) ≤ 2^n := one_le_pow₀ (by decide)
  have he : 1000 ≤ H := by unfold H;omega
  have hd' := mul_pos hd (by omega : 0 < H)
  have hb : (57000*(d*H)) * (57000*(d*H)) ≤ toll d m := by
    unfold H toll
    have := mul_le_mul_of_nonneg_left hu (mul_self_nonneg d)
    linarith [mul_pos (mul_pos hd hd) hm]
  have hroom : 2*(57000*(d*H)) ≤ x := by
    by_contra! h
    have := mul_self_lt_mul_self hx.le h
    linarith
  have hi (a : ℤ) (ha : -100-56000*H ≤ a) : x ≤ 2*(x+d*a) := by
    have := mul_le_mul_of_nonneg_left (show -(57000*H) ≤ a by omega) hd.le
    rw [show d* -(57000*H) = -57000*(d*H) by ring] at this
    omega
  have hfr (a : ℤ) (ha : -100-56000*H ≤ a) : Guard (lane p x d) a :=
    lane_guard (hg _ (hi a ha)) hd
  have hinj : Function.Injective (lane p x d) := fun _ _ h =>
    mul_left_cancel₀ hd.ne' (add_left_cancel (hp h))
  have hl : Line (Earlier (lane p x d)) :=
    ⟨fun h => not_lt_of_gt h,fun h h' => lt_trans h h',
      fun h => lt_or_gt_of_ne (hinj.ne h)⟩
  refine ⟨n,hn,⟨⟨hl,by omega,?_⟩,hinj⟩,fun a ha => hfr a (by omega)⟩
  intro b hb'
  change Direction.Window _ (b-56000*H) (b+56000*H)
  refine ⟨hl,?_,fun a t ha ht _ => (hfr a (by omega)).rising ht⟩
  intro a t ha ht ht' h₁ h₂
  have hh := mul_le_mul_of_nonneg_left (show t ≤ 57000*H by omega) hd.le
  rw [show d*(57000*H)=57000*(d*H) by ring] at hh
  exact hc a t (hi _ (by omega)) ht
    ((Int.mul_self_le_mul_self (mul_pos hd ht).le hh).trans hb) ⟨h₁,h₂⟩

end Erdos195.Flare
