import Erdos195.TackClamp

/-! # The single-pair test charges a fixed positive fraction of the width -/

namespace Erdos195.Tack
open Erdos195.Span

/-- A complete passage whose gains, at *all* thresholds, never exceed
the mean rate by more than one 4096th of the board width. -/
structure Pace (p : Clock) (m n s t : ℤ) : Prop where
  board : Board p m n
  width : m = 4096*s
  large : 2048 ≤ s
  rows : m ≤ n
  start : wt (early p m 0 t) = 0
  stop : wt (early p m n t) = m
  rate : ∀ i j u, 0 ≤ i → i ≤ j → j ≤ n →
    n*gain p m i j u ≤ (j-i)*m + n*s

namespace Pace
variable {p : Clock} {m n s t i j : ℤ} (w : Pace p m n s t)

include w

theorem profile (hi : 0 ≤ i) (hi' : i ≤ n) :
    i*m - n*s ≤ n*wt (early p m i t) ∧ n*wt (early p m i t) ≤ i*m+n*s := by
  have hh (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
      n*(wt (early p m b t)-wt (early p m a t)) ≤ (b-a)*m+n*s :=
    le_trans (mul_le_mul_of_nonneg_left (wt_inc _ _) w.board.len) (w.rate a b t ha hab hb)
  have he := hh 0 i le_rfl hi hi'
  have hu := hh i n hi hi' le_rfl
  rw [w.start,sub_zero,sub_zero] at he
  rw [w.stop,mul_sub,sub_mul] at hu
  omega

theorem price (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (u : ℤ) :
    gain p m i j u ≤ wt (early p m j t) - wt (early p m i t) + 3*s := by
  have hn := lt_of_lt_of_le w.board.pos w.rows
  apply le_of_mul_le_mul_left _ hn
  have hl := w.profile hi (hij.trans hj)
  have hr := w.profile (hi.trans hij) hj
  have hh := w.rate i j u hi hij hj
  rw [sub_mul] at hh
  rw [mul_add,mul_sub,←mul_assoc,mul_comm n 3,mul_assoc]
  omega

theorem sample {a : ℤ} (ha : -1000 ≤ a) (ha' : a ≤ 1000)
    (hl : n/2+a*(n/4096)-24 ≤ i) (hr : i ≤ n/2+a*(n/4096)+24) :
    0 ≤ i ∧ i ≤ n ∧
    (2048+a)*s - wt (early p m i t) ≤ 2*s ∧ wt (early p m i t) - (2048+a)*s ≤ 2*s := by
  have hs := w.large
  have hw := w.width
  have hh := w.rows
  have hn := lt_of_lt_of_le w.board.pos hh
  have h₁ := mul_le_mul_of_nonneg_right ha (show 0 ≤ n/4096 by omega)
  have h₂ := mul_le_mul_of_nonneg_right ha' (show 0 ≤ n/4096 by omega)
  have hi : 0 ≤ i := by omega
  have hi' : i ≤ n := by omega
  refine ⟨hi,hi',?_⟩
  have ht := w.profile hi hi'
  have hl' := mul_le_mul_of_nonneg_right ha (Int.emod_nonneg n (by decide : (4096:ℤ) ≠ 0))
  have hr' := mul_le_mul_of_nonneg_right ha' (Int.emod_nonneg n (by decide : (4096:ℤ) ≠ 0))
  have hq : a*n = 4096*(a*(n/4096))+a*(n%4096) := by
    conv => lhs;rw [←Int.emod_add_mul_ediv n 4096]
    ring
  have he : |(2048+a)*n-4096*i| ≤ n := by
    rw [add_mul,abs_le]
    omega
  have he' : |n*((2048+a)*s)-i*m| ≤ n*s := by
    rw [hw,show n*((2048+a)*s)-i*(4096*s) = ((2048+a)*n-4096*i)*s by ring,
      abs_le]
    rw [abs_le] at he
    rw [←neg_mul]
    exact ⟨mul_le_mul_of_nonneg_right he.1 (by omega),mul_le_mul_of_nonneg_right he.2 (by omega)⟩
  rw [abs_le] at he'
  constructor <;> apply le_of_mul_le_mul_left _ hn <;>
    rw [mul_sub,show n*(2*s)=2*(n*s) by ring] <;> omega

theorem impossible : False := by
  have hp := w.large
  have hl := w.rows
  have hh := w.width
  apply Plot.impossible
  exact {
    p := p, m := m, n := n, t := t, s := s, c := n/2, j := n/4096, good := fun _ => True
    board := w.board.arch
    charts := w.board.charts hh (by omega) w.start w.stop 2
    width := hh, large := by omega
    stride := by omega
    loss := by
      intro i j hi hij hj _ _
      have h := w.price hi hij hj t
      have := wt_shift (early p m i t) (early p m j t)
      unfold gain at *
      omega
    flow := by
      intro i j u hi hij hj _ _
      have h := w.price hi hij hj u
      have := wt_inc (early p m i u) (early p m j u)
      unfold gain at h
      omega
    clear := by intros; trivial
    sample := by intros;exact w.sample (by assumption) (by assumption) (by assumption) (by assumption)
  }

end Pace

end Erdos195.Tack
