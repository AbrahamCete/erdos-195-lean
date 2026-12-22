import Erdos195.GaleListen
import Erdos195.SquallTrim

/-! # Charging the row walk once per incidence rather than once per path -/

namespace Erdos195.Gale
open Erdos195.Squall Finset

variable {p : Ranking} {X T k j a R D P i n C : ℕ} {E : Finset ℕ}

theorem incidence (E : Finset ℕ) (a N : ℕ) :
    ∑ i ∈ range N, #(near E (a+R*i) R k) ≤ (2*guard k+2)*E.card := by
  let f (i e : ℕ) := a+R*i ≤ e+guard k*R ∧ e < a+R*i+(guard k+2)*R
  have one (e : ℕ) : #{i ∈ range N | f i e} ≤ 2*guard k+2 := by
    let s := (range N).filter fun i => f i e
    by_cases h : s.Nonempty
    · have h₀ := (mem_filter.mp (min'_mem s h)).2
      have hh : s ⊆ Ico (s.min' h) (s.min' h+(2*guard k+2)) := by
        intro i hi
        have h₁ := (mem_filter.mp hi).2
        refine mem_Ico.mpr ⟨min'_le _ _ hi,?_⟩
        by_contra! hbad
        have hu := Nat.mul_le_mul_left R hbad
        rw [mul_add,mul_comm R (2*guard k+2),add_mul,mul_assoc] at hu
        unfold f at h₀ h₁
        rw [add_mul] at h₀
        omega
      exact (card_le_card hh).trans (by rw [Nat.card_Ico];omega)
    change s.card ≤ 2*guard k+2
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega
  calc
    _ = ∑ i ∈ range N, ∑ e ∈ E, if f i e then (1:ℕ) else 0 := by
      exact sum_congr rfl fun i _ => by rw [sum_boole,Nat.cast_id];rfl
    _ = ∑ e ∈ E, ∑ i ∈ range N, if f i e then (1:ℕ) else 0 := sum_comm
    _ ≤ ∑ _ ∈ E, (2*guard k+2) := by
      refine sum_le_sum fun e _ => ?_
      rw [sum_boole,Nat.cast_id]
      exact one e
    _ = _ := by simp [mul_comm]

theorem transfer {f c : ℕ → ℕ} (h : ∀ i < n, f i ≤ f (i+1) + c i)
    (b : ∑ i ∈ range n, c i ≤ C) (hi : i ≤ j) (hj : j ≤ n) :
    f i ≤ f j + C := by
  have hh : f i ≤ f j + ∑ l ∈ range j, c l := by
    induction j,hi using Nat.le_induction with
    | base => exact Nat.le_add_right ..
    | succ j _ ih =>
      have := ih (by omega)
      have := h j (by omega)
      rw [sum_range_succ]
      omega
  exact hh.trans (Nat.add_le_add_left
    ((sum_le_sum_of_subset (range_mono hj)).trans b) _)

theorem double {f : ℕ → ℕ} (h : ∀ i j, i ≤ j → j ≤ 6*P →
    count f (2*(R*P)+R*i) R ≤ count f (2*(R*P)+R*j) R + C) :
    2*count f (2*(R*P)) (2*(R*P)) ≤ count f (4*(R*P)) (4*(R*P)) + 4*P*C := by
  have hh (t : ℕ) (ht : 2*P ≤ t) (ht' : t ≤ 4*P) :
      count f (2*(R*P)) (2*(R*P)) ≤
        count f (2*(R*P)+R*t) (2*(R*P)) + 2*P*C := by
    have hc (i) (hi : i ∈ range (2*P)) := h i (t+i) (by omega)
      (by have := mem_range.mp hi;omega)
    have hu := sum_le_sum hc
    simp only [mul_add,←add_assoc] at hu
    rw [sum_add_distrib,←count.mult,←count.mult,sum_const,card_range,smul_eq_mul] at hu
    rwa [show R*(2*P) = 2*(R*P) by ring] at hu
  have e₁ := hh (2*P) le_rfl (by omega)
  have e₂ := hh (4*P) (by omega) le_rfl
  rw [show 2*(R*P)+R*(2*P) = 4*(R*P) by ring] at e₁
  rw [show 2*(R*P)+R*(4*P) = 4*(R*P)+2*(R*P) by ring] at e₂
  rw [show 4*(R*P) = 2*(R*P)+2*(R*P) by ring, count.add f (2*(R*P)+2*(R*P))]
  rw [show 2*(R*P)+2*(R*P)=4*(R*P) by ring]
  linarith


theorem Net.toll (v : Net p X T D ((guard k+1)*R) E)
    (hp : Function.Injective p) (h4 : Span.Protected p X)
    (lo : 3*X ≤ 4*(R*P)) (hi : R*P ≤ X) (room : 2*((guard k+2)*R) ≤ X)
    (hj : j ≤ k) (hd : 0 < D) (he : R=D*2^j) :
    2*count (tick p blank T) (2*(R*P)) (2*(R*P)) ≤
      count (tick p blank T) (4*(R*P)) (4*(R*P)) +
        4*P*(6*P*D+k*((2*guard k+2)*#E)) := by
  let c (i : ℕ) := D + k*#(near E (2*(R*P)+R*i) R k)
  have hc : ∑ i ∈ range (6*P), c i ≤ 6*P*D+k*((2*guard k+2)*#E) := by
    unfold c
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,←Finset.mul_sum]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (incidence E _ _)) _
  apply double
  intro i l hi' hl
  apply transfer _ hc hi' hl
  intro u hu
  have hh := Nat.mul_le_mul_left R (show u+1 ≤ 6*P from hu)
  rw [mul_add,mul_one,show R*(6*P)=6*(R*P) by ring] at hh
  have w := v.waiver hp h4 (a := 2*(R*P)+R*u) (by omega) (by omega) room
  have h := w.row hj hd he
  rw [mul_add,mul_one,←add_assoc]
  rw [←add_assoc]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)

end Erdos195.Gale
