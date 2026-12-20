import Erdos195.CrossingPorosity

/-!
# From crossings to total variation of actual integer paths

The path can make arbitrary additional visits between the indicated
timestamps. Only one selected visit to each point is used.
-/

open Finset

namespace Erdos195.Travel

def crosses (f : ℕ → ℤ) (T : ℕ) (s : ℤ) : ℕ :=
  ∑ i ∈ range T, if f i ≤ s ∧ s < f (i+1) then 1 else 0

def length (f : ℕ → ℤ) (T : ℕ) : ℕ :=
  ∑ i ∈ range T, (f (i+1)-f i).natAbs

def hits (p : Ranking) (L H : ℤ) (f : ℕ → ℤ) (T : ℕ) : Prop :=
  ∀ x : ℤ, L ≤ x → x ≤ H → p x ≤ T ∧ f (p x) = x

variable {f : ℕ → ℤ} {T j k n : ℕ} {s : ℤ}

private theorem grows (h : j ≤ k) : crosses f j s ≤ crosses f k s := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono h)
  intros
  omega

private theorem rise (h : j ≤ k) (lo : f j ≤ s) (hi : s < f k) :
    crosses f j s+1 ≤ crosses f k s := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst j
    omega
  | succ k ih =>
    have hj : j ≤ k := by
      by_contra!
      have : j = k+1 := by omega
      subst j
      omega
    by_cases h' : s < f k
    · exact le_trans (ih hj h') (grows (Nat.le_succ k))
    have step : crosses f (k+1) s = crosses f k s+1 := by
      simp [crosses, sum_range_succ, le_of_not_gt h',hi]
    rw [step]
    exact Nat.add_le_add_right (grows hj) 1

/-- At every cut of a whole cell the very same separated pairs give
distinct upcrossings, even when some intervening path steps are huge. -/
theorem Pack.through {p : Ranking} {L H a b : ℤ} {t : ℕ}
    (h : Pack p L H a b t n)
    (left : ∀ x, L ≤ x → x ≤ a → b ≤ H → f (p x) ≤ s)
    (right : ∀ y, b ≤ y → y ≤ H → L ≤ a → p y ≤ T ∧ s < f (p y)) :
    n ≤ crosses f T s := by
  suffices crosses f (min t T) s+n ≤ crosses f T s by omega
  induction h with
  | nil t => exact grows (min_le_right t T)
  | @cons t n x y hx hy tx xy _ ih =>
    have fx := left x hx.1 hx.2 (by omega)
    obtain ⟨py,fy⟩ := right y hy.1 hy.2 (by omega)
    have h0 : crosses f (min t T) s ≤ crosses f (p x) s := grows (by omega)
    have h1 := rise (f := f) (s := s) xy.le fx fy
    have h2 : crosses f (p y) s ≤ crosses f (min (p y+1) T) s := grows (by omega)
    omega

theorem Pack.crosses_le {p : Ranking} {L H a b : ℤ} {t : ℕ}
    (h : Pack p L H a b t n) (hf : hits p L H f T)
    (lo : a ≤ s) (hi : s < b) : n ≤ crosses f T s := by
  apply h.through
  · intro x hl hh _
    rw [(hf x hl (by omega)).2]
    omega
  · intro y hl hh _
    obtain ⟨hy,hf'⟩ := hf y (by omega) hh
    exact ⟨hy,by omega⟩

private theorem price (x y a : ℤ) (N : ℕ) :
    (∑ i ∈ range N, if x ≤ a+i ∧ a+i < y then 1 else 0) ≤ (y-x).natAbs := by
  rw [sum_ite]
  simp only [sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
  have sub : #(filter (fun i : ℕ => x ≤ a+i ∧ a+i < y) (range N)) ≤ #(Ico x y) := by
    apply card_le_card_of_injOn (fun i : ℕ => a+(i:ℤ))
    · exact fun _ hi => mem_Ico.mpr (mem_filter.mp hi).2
    · intro i _ j _ he
      simp only [add_right_inj, Int.natCast_inj] at he
      exact he
  rw [Int.card_Ico] at sub
  omega

theorem cost (f : ℕ → ℤ) (T : ℕ) (a : ℤ) (N : ℕ) :
    mass (crosses f T) a N ≤ length f T := by
  unfold length mass crosses
  rw [sum_comm]
  exact sum_le_sum fun i _ => price _ _ _ _

/-- At most `(R-1)^j·k` among `R^j·k` thresholds have fewer than n
upcrossings. The hypothesis on the selected visits is only local. -/
theorem Grid.few {R : ℕ} {p : Ranking} {L H : ℤ} (hg : Grid n R)
    (hp : Function.Injective p) (hc : Clean p L H) (hf : hits p L H f T)
    (k j : ℕ) (a : ℤ) (hl : L ≤ a) (hh : a+((R^j*k:ℕ):ℤ) ≤ H) :
    mass (fun s => if crosses f T s < n then 1 else 0) a (R^j*k) ≤ (R-1)^j*k := by
  apply hg.porous hp hc _ _ k j a hl hh
  · intro s
    split <;> omega
  · intro s hs
    have := hs.crosses_le hf (s := s) le_rfl (by omega)
    split <;> omega

end Erdos195.Travel
