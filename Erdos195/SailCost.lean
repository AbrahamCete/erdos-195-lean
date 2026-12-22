import Erdos195.SailTelescope
import Erdos195.BranchRate

/-!
# Choosing loss precision and paying for arbitrarily large packets
-/

namespace Erdos195.Sail
open Surf Surge Finset

/-- The extra spine depth needed for octave m. -/
def depth (m : ℕ) := Nat.clog 2 (m+1)

theorem depth_le (m : ℕ) : 2^depth m ≤ 2*(m+1) := by
  cases h : depth m with
  | zero => simp;omega
  | succ n =>
    have hl : 2^n < m+1 := by
      by_contra! hbad
      have hh : depth m ≤ n := Nat.clog_le_of_le_pow hbad
      omega
    rw [pow_succ'];omega

private theorem round (b : ℝ) :
    ∃ r : ℕ, (0 < r → (2:ℝ)^r ≤ b) ∧ b < 2^(r+1) := by
  classical
  have he := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ)<2)
  let n := Nat.find he
  have ht : b < (2:ℝ)^n := Nat.find_spec he
  refine ⟨n-1,fun h => ?_,ht.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  exact not_lt.mp (Nat.find_min he (show n-1 < n by omega))

variable {p : Ranking} {Z : Stop} {a : ℕ → ℕ} {B : ℕ → ℝ}

theorem precision (c : ℕ) (hb : ∀ i, 0 < B i) (hs : Summable (fun i => 1/B i)) :
    ∃ q : ℕ → ℕ, (∀ m, q m ≤ m-c) ∧ (∀ m, 0 < q m → (2:ℝ)^(q m) ≤ B m) ∧
      Summable (fun i => 1/(2:ℝ)^(q i)) := by
  choose r hr ht using fun i => round (B i)
  refine ⟨fun m => min (m-c) (r m),fun _ => min_le_left _ _,fun m h =>
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (min_le_right _ _)).trans
      (hr m (lt_min_iff.mp h).2),?_⟩
  have h₀ : Summable (fun i : ℕ => 1/(2:ℝ)^i) := by
    simpa only [one_div,inv_pow] using summable_geometric_two
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((h₀.mul_left ((2:ℝ)^c)).add (hs.mul_left 2))
  intro i
  have hi := hb i
  dsimp only
  rw [min_def]
  split
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [mul_one_div,div_le_div_iff₀ (by positivity) hi,one_mul,←pow_succ']
    exact (ht i).le

theorem limit (ha : Cheap a) : ∃ P : ℕ, ∀ n : ℕ, 8 + bill a n ≤ (P : ℝ) := by
  have h : Summable (fun j => (a (j+2):ℝ)/2^j) := Branch.cheap_shift ha 2
  obtain ⟨P,hP⟩ := exists_nat_gt (8+∑' j, (a (j+2):ℝ)/2^j)
  exact ⟨P,fun n => (add_le_add_right
    (h.sum_le_tsum (range n) (fun _ _ => by positivity)) _).trans hP.le⟩

/-- A fixed positive share on a local ray. No global density, rank
growth or avoidance assumption is imposed on the injective clock. -/
theorem mass (hp : Function.Injective p) (ha : Cheap a)
    (hb : ∀ i, 0 < B i) (hs : Summable (fun i => 1/B i)) {K : ℕ}
    (h : ∀ m ≥ K, ∀ q, (0 < q → (2:ℝ)^q ≤ B m) → Fare (deck p m) Z a q (depth m)) :
    1 ≤ 2*Z.size := by
  obtain ⟨P,hP⟩ := limit ha
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (width P+2) (by decide : (1:ℤ)<2)
  obtain ⟨q,hq,hu,hv⟩ := precision c hb hs
  have ht : Stairs p Z c (K+c) (fun i => steps c*(1/(2:ℝ)^(q i))) := by
    intro m hm D hd T
    exact (h m (by omega) _ (hu m)).octave hp (hP _) (Nat.le_pow_clog (by decide) _)
      hd (by omega) hc.le (hq m) T
  exact ht.mass hp (fun _ => by positivity) (hv.mul_left _)

end Erdos195.Sail
