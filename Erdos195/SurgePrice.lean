import Erdos195.SurgeReach

/-! # A summable logarithmic envelope makes the late comparison cost small -/

namespace Erdos195.Surge
open Tide Chord Beacon Finset

/-- Only steps 4,8,... are priced. The first two supply the phase on a band. -/
noncomputable def fee (w : Board) (j : ℕ) :=
  Nat.clog 2 ((w.starts (2^(j+2))).card + 1)

noncomputable def invoice (w : Board) (j : ℕ) : ℝ := (fee w j : ℝ) / 2^j

private theorem next (w : Board) (j : ℕ) (r : ℤ) (hr : 0 ≤ r ∧ r < 2) :
    invoice (w.down r) j ≤ 2 * invoice w (j+1) := by
  have he : fee (w.down r) j ≤ fee w (j+1) := by
    apply Nat.clog_mono_right
    rw [show j+1+2 = j+2+1 by omega, pow_succ' (2:ℤ) (j+2),w.split]
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> omega
  unfold invoice
  rw [pow_succ]
  have h : (fee (w.down r) j : ℝ) ≤ fee w (j+1) := by exact_mod_cast he
  calc
    _ ≤ (fee w (j+1) : ℝ)/2^j := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by ring

/-- A more convenient upper bound using just the original board. -/
theorem price (w : Board) (n : ℕ) :
    cost w n ≤ ∑ j ∈ range n, invoice w j := by
  induction n generalizing w with
  | zero => simp [cost]
  | succ n ih =>
    have child (r : ℤ) (hr : 0 ≤ r ∧ r < 2) :
        cost (w.down r) n ≤ 2 * ∑ j ∈ range n, invoice w (j+1) := by
      rw [mul_sum]
      exact (ih _).trans (sum_le_sum fun i _ => next w i r hr)
    have h := max_le (child 0 (by decide)) (child 1 (by decide))
    rw [cost,sum_range_succ']
    have he : invoice w 0 = toll w := by simp [invoice,fee,toll]
    linarith

def Cheap (a : ℕ → ℕ) := Summable (fun j => (a j : ℝ) / 2^j)

/-- The only scales charged at height X have stride at most 4 log₂ X. -/
def Capped (p : Ranking) (a : ℕ → ℕ) :=
  ∃ T : ℤ, ∀ X ≥ T, ∀ j : ℕ, (2:ℤ)^(2^j:ℕ) ≤ X →
    ((Board.mk p X (2*X)).starts (2^(j+2))).card < 2^(a j)

def Fades (p : Ranking) :=
  ∀ j : ℕ, ∃ T : ℤ, ∀ x ≥ T, ¬ Turn p (2^j) x

structure Quiet (p : Ranking) : Prop where
  fades : Fades p
  cap : ∃ a : ℕ → ℕ, Cheap a ∧ Capped p a

variable {p : Ranking}

theorem Fades.uniform (h : Fades p) (J : ℕ) :
    ∃ T : ℤ, ∀ j ≤ J, ∀ x ≥ T, ¬ Turn p (2^j) x := by
  induction J with
  | zero =>
    obtain ⟨T,ht⟩ := h 0
    exact ⟨T,fun j hj => by rwa [show j=0 by omega]⟩
  | succ J ih =>
    obtain ⟨S,hs⟩ := ih
    obtain ⟨T,ht⟩ := h (J+1)
    refine ⟨max S T,fun j hj x hx => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|hl
    · exact ht x (by omega)
    · exact hs j (by omega) x (by omega)

private theorem truncate {a : ℕ → ℕ} (hs : Cheap a) :
    ∃ J : ℕ, ∀ (v : ℕ → ℝ) (n : ℕ), (∀ j, 0 ≤ v j) →
      (∀ j < J, v j = 0) → (∀ j < n, v j ≤ (a j : ℝ)/2^j) →
      ∑ j ∈ range n, v j ≤ 1 := by
  let f (j : ℕ) : ℝ := (a j : ℝ)/2^j
  obtain ⟨J,hj⟩ := ((tendsto_sum_nat_add f).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
  have hsum : Summable (fun i => f (i+J)) := (summable_nat_add_iff J).mpr hs
  refine ⟨J,fun v n _ hz h => ?_⟩
  by_cases hn : n ≤ J
  · rw [sum_eq_zero (fun i hi => hz i ((mem_range.mp hi).trans_le hn))]
    norm_num
  have he : ∑ j ∈ range n, v j = ∑ i ∈ range (n-J), v (i+J) := by
    conv_lhs => rw [show n = J+(n-J) by omega,sum_range_add]
    rw [sum_eq_zero (s := range J) (fun i hi => hz i (mem_range.mp hi)), zero_add]
    exact sum_congr rfl fun i _ => by rw [add_comm]
  rw [he]
  refine le_trans (sum_le_sum (g := fun i => f (i+J)) ?_) ?_
  · intro j hj'
    exact h _ (by have := mem_range.mp hj'; omega)
  · exact (hsum.sum_le_tsum _ (fun i _ => by unfold f; positivity)).trans hj.le

/-- Uniform in the length of the board and in the number of active scales. -/
theorem Quiet.light (h : Quiet p) :
    ∃ T : ℤ, ∀ L U : ℤ, T ≤ L → U ≤ 2*L → ∀ n : ℕ,
      (∀ j < n, (2:ℤ)^(2^j:ℕ) ≤ L) → cost ⟨p,L,U⟩ n ≤ 1 := by
  obtain ⟨a,hs,A,ha⟩ := h.cap
  obtain ⟨J,hj⟩ := truncate hs
  obtain ⟨B,hb⟩ := h.fades.uniform (J+2)
  refine ⟨max A B,fun L U hl hu n hn => ?_⟩
  let w := Board.mk p L U
  refine (price w n).trans (hj (invoice w) n (fun i => by unfold invoice; positivity) ?_ ?_)
  · intro i hi
    have hem : w.starts (2^(i+2)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨⟨hl',_⟩,ht⟩ := (Board.mem _ _ _).mp hx
      exact hb (i+2) (by omega) x ((le_max_right A B).trans (hl.trans hl')) ht
    have hc : fee w i = 0 := by
      unfold fee
      rw [hem,card_empty]
      exact Nat.eq_zero_of_le_zero (Nat.clog_le_of_le_pow (by decide))
    simp [invoice,hc]
  · intro i hi
    have he : w.starts (2^(i+2)) ⊆ (Board.mk p L (2*L)).starts (2^(i+2)) := by
      intro x hx
      obtain ⟨⟨h₁,h₂⟩,ht⟩ := (Board.mem _ _ _).mp hx
      exact (Board.mem _ _ _).mpr ⟨⟨h₁,h₂.trans hu⟩,ht⟩
    have hf : fee w i ≤ a i :=
      Nat.clog_le_of_le_pow ((card_le_card he).trans_lt (ha L (by omega) i (hn _ hi)))
    exact div_le_div_of_nonneg_right (by exact_mod_cast hf) (by positivity)

end Erdos195.Surge
