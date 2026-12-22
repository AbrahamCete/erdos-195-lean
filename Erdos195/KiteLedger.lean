import Erdos195.KiteDrift

/-! # The total price of all angular windows is finite -/

namespace Erdos195.Kite

open Finset

variable {σ S T s z D k l G : ℤ} {q r : Ranking}

theorem Coupled.account (c : Coupled σ T q r)
    (a : Track σ T s q) (b : Track σ T z r)
    (d : 1 ≤ D) (w : G ≤ D) (u : s ≤ S) (v : z ≤ S)
    (f : Window σ T S D G q) (g : Window σ T S D G r)
    (i : Band σ s D k q) (j : Band σ z D l r) :
    ∃ k' l', Band σ s (3*D) k' q ∧ Band σ z (3*D) l' r ∧
      G ≤ 10000*S*(T+1+k'+l'-3*(k+l)) := by
  have t := a.tall
  have y := a.high
  have x : 0 < 10000*S := by omega
  by_cases h : T ≤ G/(10000*S)
  · have m := Int.ediv_mul_le G x.ne'
    obtain ⟨P,p⟩ := Price.choose (show 10 ≤ S by omega) t w h
      (show 10000*S*(G/(10000*S)) ≤ G by rw [mul_comm];exact m)
    obtain ⟨k',l',a',b',o⟩ := c.drift a b p u v f g i j
    refine ⟨_,_,a',b',?_⟩
    have e := Int.lt_ediv_add_one_mul_self G x
    have r : 1+G/(10000*S) ≤ T+1+k'+l'-3*(k+l) := by omega
    exact le_trans (by nlinarith only [e] : G ≤ 10000*S*(1+G/(10000*S)))
      (mul_le_mul_of_nonneg_left r x.le)
  refine ⟨_,_,a.extend d i,b.extend d j,?_⟩
  have m := (Int.ediv_lt_iff_lt_mul x).mp (lt_of_not_ge h)
  nlinarith only [m,x]

/-- Accounting over successive ternary scales. -/
noncomputable def Cost (S T : ℤ) (g : ℕ → ℤ) (n : ℕ) : ℝ :=
  ((g n:ℝ)-10000*S*((T:ℝ)+1))/(3:ℝ)^(n+1)

theorem charge {k' l' : ℤ} {n : ℕ} (g : ℕ → ℤ)
    (p : g n ≤ 10000*S*(T+1+k'+l'-3*(k+l))) :
    Cost S T g n ≤ 10000*S*((k':ℝ)+l')/3^(n+1)-10000*S*((k:ℝ)+l)/3^n := by
  have h : (g n:ℝ) ≤ 10000*S*((T:ℝ)+1+k'+l'-3*((k:ℝ)+l)) := by exact_mod_cast p
  unfold Cost
  rw [pow_succ]
  have z : 0 < (3:ℝ)^n := by positivity
  field_simp
  linarith

structure Ledger (σ T S : ℤ) (q r : Ranking) (g : ℕ → ℤ) : Prop where
  left : ∃ s, Track σ T s q ∧ Mark q s ∧ s ≤ S
  right : ∃ z, Track σ T z r ∧ Mark r z ∧ z ≤ S
  link : Coupled σ T q r
  bound : ∀ n : ℕ, 0 ≤ g n ∧ g n ≤ 3^n
  pay : ∀ n : ℕ, Window σ T S (3^n) (g n) q ∧ Window σ T S (3^n) (g n) r

variable {g : ℕ → ℤ}

theorem Ledger.run (h : Ledger σ T S q r g)
    (a : Track σ T s q) (b : Track σ T z r)
    (x : Mark q s) (y : Mark r z) (u : s ≤ S) (v : z ≤ S)
    (n : ℕ) :
    ∃ k l, Band σ s (3^n) k q ∧ Band σ z (3^n) l r ∧
      ∑ i ∈ range n, Cost S T g i ≤ 10000*S*((k:ℝ)+l)/3^n := by
  induction n with
  | zero =>
    have ns : 0 < S := by have := a.tall;have := a.high;omega
    refine ⟨1,1,by simpa using Band.base x,by simpa using Band.base y,?_⟩
    rw [sum_range_zero]
    positivity
  | succ n ih =>
    obtain ⟨k,l,i,j,d⟩ := ih
    obtain ⟨k',l',i',j',p⟩ := h.link.account a b (one_le_pow₀ (by decide)) (h.bound n).2
      u v (h.pay n).1 (h.pay n).2 i j
    refine ⟨k',l',by rwa [pow_succ'],by rwa [pow_succ'],?_⟩
    rw [sum_range_succ]
    linarith [charge g p]

end Erdos195.Kite
