import Erdos195.TidePack

/-!
# Geometrically weighted mesh counts

The split law for the 4-adic weight lets us pay at *every* branching
ancestor without paying a logarithmic multiplicity in the 2-adic sum.
-/

namespace Erdos195.Wake
open Finset Tide Chord Beacon

noncomputable section

def weight (w : Board) (n : ℕ) (d : ℝ) :=
  ∑ j ∈ range n, ((w.starts (2^j)).card:ℝ) / d^j

def meter (w : Board) (n : ℕ) := weight w n 4
def scale (w : Board) (n : ℕ) := weight w n 2
def toll (w : Board) (n : ℕ) := 2*scale w n - meter w n

variable {w : Board} {n : ℕ}

theorem weight_split (w : Board) (n : ℕ) (d : ℝ) :
    weight w (n+1) d = (w.starts 1).card +
      (weight (w.down 0) n d + weight (w.down 1) n d) / d := by
  unfold weight
  rw [sum_range_succ',← sum_add_distrib,div_eq_mul_inv (∑ i ∈ range n, _) d,sum_mul,add_comm]
  simp only [pow_zero,div_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ' (2:ℤ),w.split,Nat.cast_add,pow_succ d,← div_eq_mul_inv,← add_div,div_div]

theorem meters (w : Board) (n : ℕ) :
    meter w (n+1) = (w.starts 1).card +
      (meter (w.down 0) n + meter (w.down 1) n)/4 := weight_split w n 4

theorem nonneg (w : Board) (n : ℕ) : 0 ≤ meter w n := by
  unfold meter weight
  exact sum_nonneg fun _ _ => by positivity

theorem bound (w : Board) (n : ℕ) : meter w n ≤ scale w n := by
  unfold meter scale weight
  apply sum_le_sum
  intro j _
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) j)

theorem charge (w : Board) (n : ℕ) :
    0 ≤ toll w n ∧ toll w n ≤ 2*scale w n := by
  unfold toll
  have := nonneg w n
  have := bound w n
  constructor <;> linarith

theorem balance (w : Board) (n : ℕ) :
    toll w (n+1) =
      meter w (n+1) + (toll (w.down 0) n + toll (w.down 1) n)/2 := by
  unfold toll scale
  rw [meters,weight_split w n 2]
  ring

theorem child_meter (w : Board) (n : ℕ) (r : ℤ) (hr : 0 ≤ r) (hr' : r < 2) :
    meter (w.down r) n ≤ 4*meter w (n+1) := by
  rw [meters]
  have := nonneg (w.down 0) n
  have := nonneg (w.down 1) n
  have ht : 0 ≤ ((w.starts 1).card:ℝ) := by positivity
  rcases show r=0 ∨ r=1 by omega with rfl|rfl <;> linarith

theorem at_mesh (w : Board) {j n : ℕ} (hj : j < n) :
    ((w.starts (2^j)).card:ℝ) / 4^j ≤ meter w n := by
  exact single_le_sum (f := fun i : ℕ => ((w.starts (2^i)).card:ℝ) / 4^i)
    (fun _ _ => by positivity) (mem_range.mpr hj)

theorem small_flat (h : meter w (n+3) ≤ 1/16) :
    Flat w.p w.lo w.hi 2 := by
  have h₀ := at_mesh w (show 0 < n+3 by omega)
  have h₁ := at_mesh w (show 1 < n+3 by omega)
  norm_num at h₀ h₁
  apply flat_of
  · intro x hx ht
    have hc : 0 < (w.starts 1).card := card_pos.mpr ⟨x,(Board.mem _ _ _).mpr ⟨hx,ht⟩⟩
    have : (1:ℝ) ≤ (w.starts 1).card := by exact_mod_cast hc
    linarith
  · intro x hx ht
    have hc : 0 < (w.starts 2).card := card_pos.mpr ⟨x,(Board.mem _ _ _).mpr ⟨hx,ht⟩⟩
    have : (1:ℝ) ≤ (w.starts 2).card := by exact_mod_cast hc
    linarith

end
end Erdos195.Wake
