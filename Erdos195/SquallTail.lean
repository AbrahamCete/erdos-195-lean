import Erdos195.SquallDrop
import Erdos195.SailRays

/-! # Masked time-cut laws, including freshly charged exceptions -/

namespace Erdos195.Squall
open Erdos195.Span Finset Filter

variable {p : Ranking} {X d B a T : ℕ} {M E : ℕ → Prop}

/-- At the next instant the surviving ranks need only be tested on
unstopped columns. An exceptional set may disappear at the next test. -/
theorem move (hp : Function.Injective p) (h4 : Protected p X)
    (hd : 0 < d) (hb : 0 < B) (hf : Fits X d B)
    (hM : Period M d) (hE : Period E d)
    (h : ∀ i, Hit p X d B i → M i ∨ E i) (T : ℕ) :
    mass p M T X ≤ mass p M T (2*X) + density E d + 67/B := by
  obtain ⟨q⟩ := deal hd hb hf
  have ht := q.drop hp h4 (M := fun i => E i ∨ M i)
    ⟨fun _ _ g => or_congr (hE g) (hM g),fun i hi => (h i hi).symm⟩ T
  have hi := mass.extra (p := p) (T := T) (N := M) hd hb
    ((Nat.mul_le_mul_left B (Nat.le_mul_of_pos_right _ q.size)).trans
      (q.small.trans (show X ≤ 2*X by omega))) hE
  rw [show (67:ℝ)/B = 1/(B:ℝ) + 66/B by rw [←add_div];norm_num]
  rw [←add_assoc]
  exact (mass.mono fun _ => Or.inr).trans (ht.trans (add_le_add_left hi _))

theorem protected_tail (h : Surge.TailFree p) :
    ∀ᶠ k : ℕ in atTop, Protected p (↑(2^k:ℕ)) := by
  obtain ⟨t,ht⟩ := h
  filter_upwards [eventually_ge_atTop t.toNat] with k hk
  intro a b ha _ _ hb
  have hh := Nat.lt_two_pow_self (n := k)
  exact ht _ (max a (3*b-2*a)) (show t ≤ (↑(2^k:ℕ):ℤ) by omega)
    a b ⟨ha,le_max_left ..⟩ ⟨hb,le_max_right ..⟩

theorem begin_mass (p : Ranking) (X : ℕ) (hx : 0 < X) :
    ∃ T, ∀ M, mass p M T X = 1 := by
  obtain ⟨T,ht⟩ := horizon p (4*X)
  refine ⟨T,fun M => ?_⟩
  have he : count (tick p M T) (2*X) (2*X) = 2*X := by
    refine (sum_congr rfl (g := fun _ => 1) ?_).trans (by simp)
    intro i hi
    have := mem_range.mp hi
    exact tick_one (.inr (ht _ (by omega)))
  unfold mass
  rw [he]
  push_cast
  exact div_self (by positivity)

theorem end_mass (hp : Function.Injective p) (T : ℕ) :
    ∀ᶠ k : ℕ in atTop, mass p blank T (2^k) = 0 := by
  obtain ⟨n,hn⟩ := radius hp T
  filter_upwards [eventually_ge_atTop n] with k hk
  have he : count (tick p blank T) (2*2^k) (2*2^k) = 0 := by
    apply sum_eq_zero
    intro i _
    have := Nat.lt_two_pow_self (n := k)
    exact tick_zero id (hn _ (by omega))
  simp only [mass,he,Nat.cast_zero,zero_div]

/-- A schedule may change all its parameters. Only the live mask
needs to be transported from one octave to the next. -/
def Walk (p : Ranking) (A : ℕ → ℕ → Prop) (f : ℕ → ℝ) :=
  ∀ᶠ k : ℕ in atTop, ∀ T, mass p (A k) T (2^k) ≤
    mass p (A (k+1)) T (2^(k+1)) + f k

variable {A : ℕ → ℕ → Prop} {f : ℕ → ℝ}

theorem Walk.full (h : Walk p A f) (hf : ∀ i, 0 ≤ f i) (hs : Summable f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ T, ∀ᶠ k : ℕ in atTop, 1-ε < mass p (A k) T (2^k) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  obtain ⟨c,hc⟩ := eventually_atTop.1
    ((tendsto_sum_nat_add f).eventually (gt_mem_nhds he))
  let a := max b c
  obtain ⟨T,ht⟩ := begin_mass p (2^a) (by positivity)
  have hh (n : ℕ) : 1 ≤ mass p (A (n+a)) T (2^(n+a)) + ∑ i ∈ range n, f (i+a) := by
    induction n with
    | zero => simp [ht]
    | succ n ih =>
      have h₀ := hb (n+a) (by unfold a;omega) T
      rw [sum_range_succ,show n+1+a=n+a+1 by omega]
      linarith
  refine ⟨T,?_⟩
  filter_upwards [eventually_ge_atTop a] with k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hl := ((summable_nat_add_iff a).mpr hs).sum_le_tsum (range n) (fun _ _ => hf _)
  rw [add_comm a n]
  linarith [hh n,hc a (le_max_right ..)]

theorem density.nonneg (M : ℕ → Prop) (d : ℕ) : 0 ≤ density M d := by
  unfold density;positivity

theorem heat (hp : Function.Injective p) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : Walk p (fun _ => blank) f) : ¬Summable f := by
  intro hs
  obtain ⟨T,ht⟩ := h.full hf hs (show (0:ℝ) < 1 by norm_num)
  obtain ⟨k,hk,hz⟩ := (ht.and (end_mass hp T)).exists
  linarith

end Erdos195.Squall
