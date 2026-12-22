import Erdos195.CrestFork

/-! # Arbitrary-length rows, with an erasure penalty independent of the ambient octave -/

namespace Erdos195.Crest
open Erdos195.Gale Erdos195.Squall Finset

variable {p : Ranking} {T a n d c D j : ℕ} {E : Finset ℕ}

theorem Charged.lane (h : Charged p T a n D E)
    (hd : 0 < d) (dv : D ∣ d) (hw : n ≤ d*2^j) :
    census p T a n d c ≤ census p T (a+n) n d c + (j+1) + j^2*#(seen E d c) := by
  induction j generalizing d c with
  | zero =>
    have hn : n ≤ d := by simpa using hw
    have := (census.cap p T a n d c).trans (single hn hd)
    omega
  | succ j ih =>
    by_cases hn : n ≤ d
    · have := (census.cap p T a n d c).trans (single hn hd)
      omega
    have hw' : n ≤ d*2*2^j := by rw [pow_succ'] at hw; rwa [mul_assoc]
    have gt : 0 < d*2 := by omega
    have v := dvd_mul_of_dvd_left dv 2
    have u := ih (c := c) gt v hw'
    have w := ih (c := c+d) gt v hw'
    have k := Nat.mul_le_mul_left (j^2) (seen.split E c hd)
    have z := Nat.mul_le_mul_left #(seen E d c) (show j^2 ≤ (j+1)^2 by gcongr;omega)
    rw [mul_comm #(seen E d c),mul_comm #(seen E d c)] at z
    rw [mul_add] at k
    rw [census.split _ _ _ _ _ hd,census.split _ _ (a+n) _ _ hd]
    by_cases f : Falls p T a n (d*2) c
    · by_cases g : Falls p T a n (d*2) (c+d)
      · have ge := h d c dv hd (by omega) f g
        have s : j^2*#(seen E d c)+j ≤ (j+1)^2*#(seen E d c) := by
          rw [show (j+1)^2=j^2+(2*j+1) by ring,add_mul]
          have := Nat.le_mul_of_pos_right (2*j+1) ge
          omega
        omega
      unfold Falls at g;omega
    unfold Falls at f;omega

theorem Charged.row (h : Charged p T a n D E) (hd : 0 < D) (hw : n ≤ D*2^j) :
    count (tick p blank T) a n ≤ count (tick p blank T) (a+n) n +
      D*(j+1) + j^2*E.card := by
  rw [census.row _ _ _ _ hd,census.row _ _ _ _ hd]
  apply le_trans (sum_le_sum (s := range D)
    (fun c _ => h.lane (c := c) hd dvd_rfl hw))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,←Finset.mul_sum]
  have := seen.sum D E 0
  simp only [zero_add] at this
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _

end Erdos195.Crest
