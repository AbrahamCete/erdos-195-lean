import Erdos195.SailEmbed

/-!
# Exact-cell coverage: isolated short turns or longer packets

No loss in the scale indices under passage to a cylinder. Short
events are marked at j and the packet alternative at the *full* j+h,
not just at the coarser scale used to compute its tariff.
-/

namespace Erdos195.Sail
open Surf Surge Erdos195.Span

def Audit (p : Ranking) (Z : Stop) (a : ℕ → ℕ) (B : ℕ → ℝ) (J M : ℕ) :=
  ∀ m ≥ M, ∀ j ≥ J, (2:ℝ)^j ≤ B m →
    (∀ x, Event (bank p m) j x → Z.mark j x) ∧
    ∀ h : ℕ, 2^h ≤ 8*(m+1) → ∀ x, Signal (bank p m) (j+h) (a h) x → Z.mark (j+h) x

variable {p : Ranking} {Z : Stop} {a : ℕ → ℕ} {B : ℕ → ℝ}
  {m q k J M : ℕ} {r : ℤ}

theorem Audit.fare (h : Audit p Z a B J M) (hk : k ≥ J) (hr : r ∈ row (2^k))
    (hm : m ≥ M) (hq : 0 < q → (2:ℝ)^q ≤ B (k+m)/2^k) :
    Fare (deck (zoom p k r) m) (Z.part k r) a q (depth m) := by
  have pay (hp : 0 < q) (j : ℕ) (hj : j ≤ q) : (2:ℝ)^(k+j) ≤ B (k+m) := by
    rw [pow_add,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp
      ((pow_le_pow_right₀ (by norm_num) hj).trans (hq hp))
  constructor
  · intro hp i hi x he
    exact (h _ (by omega) _ (by omega) (pay hp i hi)).1 _ (he.map hr)
  intro j hj i hi x he
  rw [Stop.part_mark,← Nat.add_assoc]
  have hw : 2^i ≤ 8*(k+m+1) := by
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    rw [pow_add] at hu
    norm_num at hu
    have := depth_le m
    omega
  apply (h _ (by omega) _ (by omega) (pay (by omega) j hj.le)).2 i hw
  rw [Nat.add_assoc]
  exact he.map hr

/-- Enlarging the mask by a factor two cost us half the total measure
at the root. Repeating inside each cylinder removes the loss entirely. -/
theorem Audit.full (hp : Function.Injective p) (ha : Cheap a)
    (hb : ∀ i, 0 < B i) (hs : Summable (fun i => 1/B i))
    (h : Audit p Z a B J M) : Z.size = 1 := by
  apply Stop.full (j := J) (C := 2)
  intro k hk r hr
  have ht : Summable (fun i => 1/(B (k+i)/2^k)) := by
    apply (((summable_nat_add_iff k).mpr hs).mul_left ((2:ℝ)^k)).congr
    intro i
    rw [Nat.add_comm i k]
    field_simp
  exact mass (zoom_inj hp k r) ha (fun _ => div_pos (hb _) (by positivity)) ht
    (K := M) (fun _ hm _ hq => h.fare hk hr hm hq)

/-- Bound the entire triple width by both 2^m and the stated tariff,
even when the user gives very generous prices at some octaves. -/
noncomputable def cap (B : ℕ → ℝ) (m : ℕ) := min (B m) (2^m/((m:ℝ)+1))/16

theorem cap_pos (hb : ∀ i, 0 < B i) (m : ℕ) : 0 < cap B m := by
  have := hb m
  unfold cap;positivity

theorem cap_sum (hb : ∀ i, 0 < B i) (hs : Summable (fun i => 1/B i)) :
    Summable (fun i => 1/cap B i) := by
  have hc : Summable (fun i : ℕ => ((i:ℝ)+1)/2^i) := by
    have hh := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1/2:ℝ)‖ < 1)
    simpa only [one_div,inv_pow,pow_one,add_mul,one_mul,div_eq_mul_inv] using
      hh.add summable_geometric_two
  apply Summable.of_nonneg_of_le (fun i => (one_div_pos.mpr (cap_pos hb _)).le)
    _ ((hs.add hc).mul_left 16)
  intro i
  have hi := hb i
  dsimp only [cap]
  rw [min_def]
  split <;> field_simp <;> nlinarith [show (0:ℝ) < 2^i by positivity]

end Erdos195.Sail
