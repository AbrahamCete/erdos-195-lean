import Erdos195.Certificate
import Erdos195.Criterion

/-!
# Sharp radius of a binary-tail prefix through two and minus two

For a prefix beginning with 0,1 and containing the five central integers,
radius 57 is necessary and sufficient. The upper witness even uses the
same tail preference (ones first) at every node.
-/

namespace Erdos195

theorem radius_lower {p : Ranking} {n : ℕ} (hi : Function.Injective p)
    (hf : FirstTwo p) (hc : Covers p n 2) (hg : Good p n) :
    ∃ x : ℤ, p x < n ∧ 57 ≤ x.natAbs := by
  by_contra he
  apply Radius.impossible ⟨⟨p, n, hi, hg.1, hf, hc, ?_, by decide⟩, hg.2⟩
  exact fun x hx => le_of_not_gt (fun h => he ⟨x, h, hx⟩)

namespace Radius

/-- All points not listed in the word have ranks after the cut. -/
def fromWord (w : List ℤ) (x : ℤ) : ℕ :=
  if x ∈ w then w.idxOf x else w.length + (if x < 0 then 2*x.natAbs else 2*x.natAbs+1)

theorem fromWord_old {w : List ℤ} {x : ℤ} : fromWord w x < w.length ↔ x ∈ w := by
  unfold fromWord
  split
  · exact List.idxOf_lt_length_iff
  · simp [*]

theorem fromWord_inj (w : List ℤ) : Function.Injective (fromWord w) := by
  intro x y he
  have hm : x ∈ w ↔ y ∈ w := by rw [← fromWord_old, he, fromWord_old]
  by_cases hx : x ∈ w
  · simpa [fromWord, hx, hm.mp hx, List.idxOf_inj hx] using he
  · have hy := mt hm.mpr hx
    simp only [fromWord, hx, hy, ↓reduceIte] at he
    split_ifs at he <;> omega

/-- Ones are favoured at every bit split. -/
def ones : Preference := fun _ _ => 1

private theorem cmp_one (c d : ℤ) (k : ℕ)
    (he : c % 2^k = d % 2^k) (hc : c / 2^k % 2 = 0) (hd : d / 2^k % 2 = 1) :
    code ones d < code ones c := by
  have hb : bit ones k (c % 2^k) = 1 := by
    rw [bit_canonical _ _ (Int.emod_nonneg _ (by positivity)) (Int.emod_lt_of_pos _ (by positivity))]
    rfl
  have heq : ∀ x : ℤ, 2^k*(x / 2^k) + (x % 2^k) = x :=
    fun x => (add_comm _ _).trans (Int.emod_add_mul_ediv _ _)
  have h := (code_split ones k (c % 2^k) (a := d/2^k) (b := c/2^k)
    (by omega)).mpr (hd.trans hb.symm)
  rw [heq, he, heq] at h
  exact h

/-- Direct finite test: reflected point already seen; or the fourth
already seen before the third; or both absent with a specified split. -/
def Check (w : List ℤ) (a b : ℤ) : Prop :=
  let p := fromWord w
  let c := 2*b-a
  let d := 3*b-2*a
  p a < p b →
    p c ≤ p b ∨
    (p d < w.length ∧ p d < p c) ∨
    (w.length ≤ p c ∧ w.length ≤ p d ∧ ∃ k ∈ List.range 7,
      c % 2^k = d % 2^k ∧ c / 2^k % 2 = 0 ∧ d / 2^k % 2 = 1)

instance (w : List ℤ) (a b : ℤ) : Decidable (Check w a b) := by
  unfold Check
  infer_instance

theorem safe_from_check {w : List ℤ} (hc : ∀ a ∈ w, ∀ b ∈ w, Check w a b) :
    Safe (fromWord w) w.length := by
  refine ⟨ones, ?_⟩
  intro a b hab hbc hcd
  by_cases hb : w.length ≤ fromWord w b
  · have ht := (hbc.resolve_left (fun h => not_lt_of_ge hb h.1)).2
    have hu := (hcd.resolve_left (fun h => not_lt_of_ge ht.1 h.1)).2.2
    exact binary_no_three ht.2 (by rw [show 2*(2*b-a)-b = 3*b-2*a by ring]; exact hu)
  have ho := hab.resolve_right (fun h => hb h.2.1)
  have hgt := (hbc.resolve_right (fun h => hb h.1)).2
  rcases hc a (fromWord_old.mp ho.1) b (fromWord_old.mp (lt_of_not_ge hb)) ho.2 with
    h | ⟨hd,hlt⟩ | ⟨hc',hd',k,_,he,hc'',hd''⟩
  · exact not_le_of_gt hgt h
  · exact lt_asymm hlt (hcd.resolve_right (fun h => not_le_of_gt hd h.2.1)).2
  · exact lt_asymm (cmp_one _ _ k he hc'' hd'')
      (hcd.resolve_left (fun h => not_lt_of_ge hc' h.1)).2.2

def word : List ℤ := [0, 1, 3, 2, -7, -5, -2, -57, -41, -49, -27, -33, -1, -17]

set_option maxHeartbeats 3200000 in
theorem word_safe : Safe (fromWord word) word.length := by
  apply safe_from_check
  decide +kernel

theorem word_first : FirstTwo (fromWord word) := by
  refine ⟨by decide, ?_⟩
  intro x hx hx'
  have he : fromWord word 1 = 1 := by decide
  rw [he]
  by_cases hm : x ∈ word
  · simp only [fromWord, hm, ↓reduceIte]
    unfold word
    rw [List.idxOf_cons_ne _ (Ne.symm hx), List.idxOf_cons_ne _ (Ne.symm hx')]
    omega
  · have := le_of_not_gt (mt fromWord_old.mp hm)
    have : word.length = 14 := by decide
    omega

theorem word_cover : Covers (fromWord word) word.length 2 := by
  intro x hx
  have : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

theorem word_bound : Within (fromWord word) word.length 57 := by
  intro x hx
  have h : ∀ y ∈ word, Int.natAbs y ≤ 57 := by decide
  exact le_of_not_gt (fun he => not_le_of_gt hx (h x (fromWord_old.mp he)))

end Radius

/-- The least possible maximum magnitude of a 0,1-initial binary-tail
cut covering [-2,2] is exactly 57. -/
theorem sharp_radius :
    IsLeast {r : ℕ | ∃ (p : Ranking) (n : ℕ), Function.Injective p ∧ FirstTwo p ∧
      Covers p n 2 ∧ Safe p n ∧ Within p n r} 57 := by
  constructor
  · exact ⟨_, _, Radius.fromWord_inj _, Radius.word_first, Radius.word_cover,
      Radius.word_safe, Radius.word_bound⟩
  · rintro r ⟨p, n, hi, hf, hc, hs, hw⟩
    obtain ⟨x,hx,hx'⟩ := radius_lower hi hf hc (hs.good hi)
    exact hx'.trans (le_of_not_gt (fun h => not_lt_of_ge (hw x h) hx))

end Erdos195
