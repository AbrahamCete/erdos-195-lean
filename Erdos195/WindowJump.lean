import Erdos195.DirectionTier

/-!
# A quantitative single-jump lemma

The margin 34(b-a)-36d pays for every step tripling, including
the possible displacement of the left endpoint by -2d.
-/

namespace Erdos195.Direction.Tier
open Directional

variable {R : RelationZ} {L H a b d : ℤ}

private theorem separate (w : Tier R L H) (hd : 0 < d) (he₀ : d%4 ≠ 0) (hj : Jump R a d)
    (hk : Jump R b d) (n : ℕ) (hn : 0 < n) (he : b = a+n*d)
    (hl₀ : L ≤ a) (hu₀ : b+2*d ≤ H)
    (hl : L ≤ a-(34*(b-a)-36*d)) (hu : b+(34*(b-a)-36*d) ≤ H) : False := by
  induction n using Nat.strong_induction_on generalizing a b d with
  | h n ih =>
    by_cases h₁ : n = 1
    · subst n
      simp only [Nat.cast_one,one_mul] at he
      apply w.rising a d hl₀ hd (by omega) (by omega) hj.1 hj.2
      simpa only [show b+d = a+2*d by omega,show b+2*d = a+3*d by omega] using hk.2
    by_cases h₂ : n = 2
    · subst n
      simp only [Nat.cast_ofNat] at he
      apply w.rising a d hl₀ hd (by omega) (by omega) hj.1 hj.2
      simpa only [he,show a+2*d+d = a+3*d by omega] using hk.1
    have hg : 3*d ≤ n*d := mul_le_mul_of_nonneg_right (by omega) hd.le
    have hp : 0 < 3*d := by omega
    by_cases h₀ : n%3 = 0
    · refine ih (n/3) (by omega) hp (by omega) (w.push_three hd he₀ (by omega) (by omega) hj)
        (w.push_three hd he₀ (by omega) (by omega) hk) (by omega) ?_
        (by omega) (by omega) (by omega) (by omega)
      have hn' : (n:ℤ) = ((n/3:ℕ):ℤ)*3 := by omega
      rw [he,hn']; ring
    by_cases hr : n%3 = 2
    · refine ih (n/3) (by omega) hp (by omega) (w.push_three hd he₀ (by omega) (by omega) hj)
        (w.middle_three hd he₀ (by omega) (by omega) hk) (by omega) ?_
        (by omega) (by omega) (by omega) (by omega)
      have hn' : (n:ℤ) = ((n/3:ℕ):ℤ)*3+2 := by omega
      rw [he,hn']; ring
    · refine ih (n/3+1) (by omega) hp (by omega) (w.middle_three hd he₀ (by omega) (by omega) hj)
        (w.push_three hd he₀ (by omega) (by omega) hk) (by omega) ?_
        (by omega) (by omega) (by omega) (by omega)
      have hn' : (n:ℤ) = ((n/3+1:ℕ):ℤ)*3-2 := by omega
      rw [he,hn']; ring

def Alone (R : RelationZ) (B : ℤ) := ∀ a b d : ℤ,
  -B ≤ a → a ≤ B → -B ≤ b → b ≤ B → 0 < d → d ≤ B → d%4 ≠ 0 →
    d ∣ b-a → Jump R a d → Jump R b d → a = b

theorem alone (w : Tier R L H) {B : ℤ}
    (hl : L ≤ -70*B) (hu : 70*B ≤ H) : Alone R B := by
  have aux {x y t : ℤ} (hx : -B ≤ x) (hy : y ≤ B) (hxy : x < y)
      (ht : 0 < t) (ht' : t ≤ B) (h₀ : t%4 ≠ 0) (he : t ∣ y-x) (hj : Jump R x t) (hk : Jump R y t) :
      False := by
    obtain ⟨z,hz⟩ := he
    have hz' : 0 < z := pos_of_mul_pos_right (show 0 < t*z by omega) ht.le
    apply w.separate ht h₀ hj hk z.toNat (by omega) _ (by omega) (by omega) (by omega) (by omega)
    rw [Int.toNat_of_nonneg hz'.le,mul_comm z t]; omega
  intro x y t hx hx' hy hy' ht ht' h₀ he hj hk
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · exact (aux hx hy' hxy ht ht' h₀ he hj hk).elim
  · exact hxy
  · have hs : t ∣ x-y := by
      obtain ⟨z,hz⟩ := he
      exact ⟨-z,by rw [mul_neg]; omega⟩
    exact (aux hy hx' hxy ht ht' h₀ hs hk hj).elim

end Erdos195.Direction.Tier
