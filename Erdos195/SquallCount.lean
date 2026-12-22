import Erdos195.SquallScore

/-! # Exact and inexact block lengths in a parallel lane test -/

namespace Erdos195.Squall
open Finset Erdos195.Span

variable {p : Ranking} {X d B a b c n t D m : ℕ} {M : ℕ → Prop} {f : ℕ → ℕ}

theorem count.add (f : ℕ → ℕ) (a b c : ℕ) :
    count f a (b+c) = count f a b + count f (a+b) c := by
  simp only [count,sum_range_add,add_assoc]

theorem count.mono (h : ∀ i, f i ≤ t) (a n : ℕ) :
    count f a n ≤ n*t := by
  simpa only [count,card_range,smul_eq_mul] using
    sum_le_card_nsmul (range n) (fun i => f (a+i)) t (fun _ _ => h _)

theorem count.unit (h : ∀ i, f i ≤ 1) (a n : ℕ) : count f a n ≤ n :=
  by simpa using count.mono h a n

theorem count.grow (f : ℕ → ℕ) (a : ℕ) (h : b ≤ c) :
    count f a b ≤ count f a c := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [count.add];omega

theorem count.move (h : ∀ i, f i ≤ 1) (a n D : ℕ) :
    count f a n ≤ count f (a+D) n + D := by
  have hh := count.grow f a (Nat.le_add_left n D)
  rw [count.add] at hh
  have := count.unit h a D
  omega

theorem count.mult (f : ℕ → ℕ) (a d m : ℕ) :
    count f a (d*m) = ∑ i ∈ range m, count f (a+d*i) d := by
  induction m with
  | zero => simp [count]
  | succ m ih => rw [Nat.mul_succ,count.add,ih,sum_range_succ]

theorem count.split (f : ℕ → ℕ) (a d m : ℕ) :
    count f a (d*m) = ∑ r ∈ range d, lane f (a+r) d m := by
  rw [count.mult]
  unfold count lane
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun i _ =>
    congrArg f (add_right_comm _ _ _)

/-- The mark may record any earlier history, provided it has period
d and covers every hit of this test. -/
def Covers (p : Ranking) (X d B : ℕ) (M : ℕ → Prop) :=
  Period M d ∧ ∀ a, Hit p X d B a → M a

namespace Deal
variable (q : Deal X d B) (hp : Function.Injective p) (h4 : Protected p X)
  (z : Covers p X d B M)

include q hp h4 z

theorem block (lo : 2*X ≤ a) (hi : a+(n+1)*(d*q.m) ≤ 8*X) (T : ℕ) :
    count (tick p M T) a (d*q.m) ≤
      count (tick p M T) (a+n*(d*q.m)) (d*q.m) + d*(65*w^q.k) := by
  have hd : d ≤ X := (Nat.le_mul_of_pos_right _ q.size).trans q.short
  rw [count.split,count.split]
  have hb (r : ℕ) (hr : r ∈ range d) :
      lane (tick p M T) (a+r) d q.m ≤
        lane (tick p M T) (a+n*(d*q.m)+r) d q.m + 65*w^q.k := by
    have := mem_range.mp hr
    rw [add_right_comm a (n*(d*q.m))]
    exact q.row hp h4 (by omega) (by omega) z.1 (z.2 _) T
  have hh := sum_le_sum hb
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at hh
  exact hh

theorem whole (lo : 2*X ≤ a) (hi : a+n*(d*q.m)+(d*q.m)*t ≤ 8*X) (T : ℕ) :
    count (tick p M T) a (d*q.m*t) ≤
      count (tick p M T) (a+n*(d*q.m)) (d*q.m*t) + t*(d*(65*w^q.k)) := by
  rw [count.mult _ _ (d*q.m),count.mult _ _ (d*q.m)]
  have hb (i : ℕ) (hi' : i ∈ range t) :
      count (tick p M T) (a+d*q.m*i) (d*q.m) ≤
        count (tick p M T) (a+n*(d*q.m)+d*q.m*i) (d*q.m) + d*(65*w^q.k) := by
    rw [add_right_comm a (n*(d*q.m))]
    apply q.block hp h4 z (by omega) _ T
    have hh := Nat.mul_le_mul_left (d*q.m) (show i+1 ≤ t from mem_range.mp hi')
    rw [Nat.mul_succ] at hh
    rw [Nat.succ_mul]
    omega
  have hh := sum_le_sum hb
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at hh
  exact hh

/-- Neither the length nor the displacement has to be a multiple of
the row width. We pay for the two remainders only once. -/
theorem move (lo : 2*X ≤ a) (hi : a+D+t ≤ 8*X) (T : ℕ) :
    B*count (tick p M T) a t ≤
      B*count (tick p M T) (a+D) t + 65*t + 2*X := by
  let L := d*q.m
  let m := t/L
  let n := D/L
  have hl : 0 < L := Nat.mul_pos q.mesh q.size
  have hm : L*m ≤ t := Nat.mul_div_le ..
  have hn : n*L ≤ D := Nat.div_mul_le_self ..
  have em : t=L*m+t%L := (Nat.div_add_mod t L).symm
  have en : D=n*L+D%L := by rw [mul_comm n];exact (Nat.div_add_mod D L).symm
  let f := tick p M T
  have hu (i : ℕ) : f i ≤ 1 := tick_le
  have h₀ : count f a t ≤ count f a (L*m)+L := by
    conv => lhs;rw [em,count.add]
    exact Nat.add_le_add_left ((count.unit hu _ _).trans (Nat.mod_lt _ hl).le) _
  have h₁ : count f a (L*m) ≤ count f (a+n*L) (L*m)+m*(d*(65*w^q.k)) :=
    q.whole hp h4 z lo (by change a+n*L+L*m ≤ 8*X;omega) T
  have h₂ : count f (a+n*L) (L*m) ≤ count f (a+D) t + L := by
    have h := count.move hu (a+n*L) (L*m) (D%L)
    rw [add_assoc,←en] at h
    exact h.trans (Nat.add_le_add (count.grow f _ hm) (Nat.mod_lt _ hl).le)
  have h₃ : B*(m*(d*(65*w^q.k))) ≤ 65*t := by
    calc
      _ = 65*(d*(B*w^q.k)*m) := by ring
      _ ≤ 65*(d*q.m*m) := by gcongr;exact q.price
      _ ≤ 65*t := Nat.mul_le_mul_left 65 hm
  have h₄ : B*L ≤ X := q.small
  have ht := Nat.mul_le_mul_left B (show count f a t ≤
    count f (a+D) t + m*(d*(65*w^q.k)) + (L+L) by omega)
  rw [mul_add,mul_add,mul_add] at ht
  change B*count f a t ≤ B*count f (a+D) t + 65*t + 2*X
  omega

end Deal

end Erdos195.Squall
