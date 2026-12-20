import Erdos195.OctaveJump
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Many parallel fours at every eightfold seam

Use the mesh 15m in each of m translated samples. Last two positions
are on the same exterior ray. At least m/136 of the samples give one
common signed mesh multiple. Their progressions are disjoint modulo m.
-/

namespace Erdos195.Hinge.Octave

open CutBand Mantissa

def grid (m r i : ℤ) := r + m*(15*i-128)

variable {m r : ℤ} {p : Ranking} {s t : ℕ}

theorem cell (hr : 0 ≤ r) (hu : r < m) (i : ℕ) :
    (15*(i:ℤ)-128)*m ≤ grid m r i ∧ grid m r i < (15*i-127)*m := by
  unfold grid
  rw [mul_comm m, show (15*(i:ℤ)-127)*m = (15*i-128)*m+m by ring]
  omega

theorem reach (hm : 0 < m) (hr : 0 ≤ r) (hu : r < m) (i : ℕ)
    (hi : i < 267) :
    -128*m ≤ grid m r i ∧ grid m r i < 3863*m ∧
    (grid m r i < 128*m ↔ i < 18) ∧ (grid m r i < 1024*m ↔ i < 77) := by
  obtain ⟨hl,hh⟩ := cell hr hu i
  have above (a : ℤ) (h : a ≤ 15*(i:ℤ)-128) : a*m ≤ grid m r i :=
    (mul_le_mul_of_nonneg_right h hm.le).trans hl
  have below (a : ℤ) (h : 15*(i:ℤ)-127 ≤ a) : grid m r i < a*m :=
    hh.trans_le (mul_le_mul_of_nonneg_right h hm.le)
  refine ⟨above (-128) (by omega), below 3863 (by omega), ?_, ?_⟩
  · exact ⟨fun h => by_contra (fun he => (above 128 (by omega)).not_gt h),
      fun h => below _ (by omega)⟩
  · exact ⟨fun h => by_contra (fun he => (above 1024 (by omega)).not_gt h),
      fun h => below _ (by omega)⟩

def Stroke (p : Ranking) (m r q : ℤ) : Prop :=
  ∃ x : ℤ, x % m = r ∧ Walk p x (15*m*q) ∧
    -128*m ≤ x ∧ x < 3863*m ∧
    1024*m ≤ x+2*(15*m*q) ∧ 1024*m ≤ x+3*(15*m*q) ∧ x+3*(15*m*q) < 3863*m

/-- Each residue supplies a four, with an explicit finite menu of steps. -/
theorem intact {E : Finset ℤ} (hi : Function.Injective p)
    (h₁ : Approx p s (-(128*m)) (128*m) E) (h₂ : Approx p t (-(1024*m)) (1024*m) E)
    (hm : 0 < m) (hr : 0 ≤ r) (hu : r < m) (he : r ∉ E.image fun x => x % m) :
    ∃ q : ℤ, -60 ≤ q ∧ q ≤ 76 ∧ q ≠ 0 ∧ Stroke p m r q := by
  let w := fun i : ℕ => (p (grid m r i) : ℤ)
  have ih (i j : ℕ) (_ : i < 267) (_ : j < 267) (he : w i = w j) : i = j := by
    have := hi (Int.ofNat_injective he)
    unfold grid at this
    have := mul_left_cancel₀ hm.ne' (add_left_cancel this)
    omega
  have clear (i : ℕ) : grid m r i ∉ E := by
    intro h
    apply he
    exact Finset.mem_image.mpr ⟨_, h, by
      rw [grid, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr hu]⟩
  have bh (i j : ℕ) (hj : j < 267) (hb : First 18 59 i j) : w i < w j := by
    unfold First at hb
    obtain ⟨_,_,_,_⟩ := reach hm hr hu i (by omega)
    obtain ⟨_,_,_,_⟩ := reach hm hr hu j hj
    have := h₁ (grid m r i) (clear i)
    have := h₁ (grid m r j) (clear j)
    have := h₂ (grid m r i) (clear i)
    have := h₂ (grid m r j) (clear j)
    unfold w
    omega
  obtain ⟨i,j,k,l,h,ha,hb,hc⟩ := probe ih bh
  unfold Probe at h
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := h
  obtain ⟨_,_,_,_⟩ := reach hm hr hu i (by omega)
  obtain ⟨_,_,_,_⟩ := reach hm hr hu k (by omega)
  obtain ⟨_,_,_,_⟩ := reach hm hr hu l (by omega)
  let q := (j:ℤ)-i
  have eq₁ : grid m r i + 15*m*q = grid m r j := by unfold grid q; ring
  have eq₂ : grid m r i + 2*(15*m*q) = grid m r k := by
    unfold grid q
    rw [show (k:ℤ) = 2*j-i by omega]
    ring
  have eq₃ : grid m r i + 3*(15*m*q) = grid m r l := by
    unfold grid q
    rw [show (l:ℤ) = 3*j-2*i by omega]
    ring
  refine ⟨q, by unfold q; omega, by unfold q; omega, by unfold q; omega, grid m r i, ?_, ?_⟩
  · rw [grid, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr hu]
  · unfold Walk
    rw [eq₁,eq₂,eq₃]
    unfold w at *
    omega

theorem strand (hi : Function.Injective p) (h₁ : At p s (128*m)) (h₂ : At p t (1024*m))
    (hm : 0 < m) (hr : 0 ≤ r) (hu : r < m) :
    ∃ q : ℤ, -60 ≤ q ∧ q ≤ 76 ∧ q ≠ 0 ∧ Stroke p m r q :=
  intact (E := ∅) (s := s) (t := t) hi (fun x _ => h₁ x) (fun x _ => h₂ x) hm hr hu (by simp)

def menu := (Finset.Icc (-60:ℤ) 76).erase 0

set_option maxRecDepth 8192 in
/-- The arithmetic content includes disjointness: all four values of
a stroke lie in its prescribed residue r modulo m. -/
theorem resilient {E : Finset ℤ} (hi : Function.Injective p)
    (h₁ : Approx p s (-(128*m)) (128*m) E) (h₂ : Approx p t (-(1024*m)) (1024*m) E)
    (hm : 0 < m) :
    ∃ (q : ℤ) (S : Finset ℤ), q ∈ menu ∧ m ≤ E.card + 136*(S.card:ℤ) ∧
      ∀ r ∈ S, 0 ≤ r ∧ r < m ∧ r ∉ E.image (fun x => x % m) ∧ Stroke p m r q := by
  classical
  let D := Finset.Ico (0:ℤ) m
  let T := E.image (fun x => x % m)
  let F := fun q : ℤ => (D \ T).filter fun r => Stroke p m r q
  have cover : D \ T ⊆ menu.biUnion F := by
    intro r hr
    obtain ⟨h,he⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hl,hu⟩ := (show 0 ≤ r ∧ r < m from Finset.mem_Ico.mp h)
    obtain ⟨q,ha,hb,hc,hs⟩ := intact hi h₁ h₂ hm hl hu he
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_erase.mpr ⟨hc, Finset.mem_Icc.mpr ⟨ha,hb⟩⟩,
      Finset.mem_filter.mpr ⟨hr,hs⟩⟩
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image menu (fun z => (F z).card)
    ⟨1,by norm_num [menu]⟩
  refine ⟨q, F q, hq, ?_, ?_⟩
  · have hcard : (D \ T).card ≤ ∑ _z ∈ menu, (F q).card :=
      ((Finset.card_le_card cover).trans Finset.card_biUnion_le).trans
        (Finset.sum_le_sum hmax)
    have hm' : menu.card = 136 := by
      unfold menu
      rw [Finset.card_erase_of_mem (by norm_num), Int.card_Icc]
      rfl
    have hh := Finset.card_sdiff_add_card_inter D T
    have hu : (D ∩ T).card ≤ E.card :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
    simp only [Finset.sum_const, nsmul_eq_mul, hm'] at hcard
    have hd : D.card = m.toNat := by simp [D]
    omega
  · intro r hr
    obtain ⟨hr,hs⟩ := Finset.mem_filter.mp hr
    obtain ⟨h,he⟩ := Finset.mem_sdiff.mp hr
    exact ⟨(Finset.mem_Ico.mp h).1, (Finset.mem_Ico.mp h).2, he, hs⟩

theorem parallel (hi : Function.Injective p) (h₁ : At p s (128*m)) (h₂ : At p t (1024*m))
    (hm : 0 < m) :
    ∃ (q : ℤ) (S : Finset ℤ), q ∈ menu ∧ m ≤ 136*(S.card:ℤ) ∧
      ∀ r ∈ S, 0 ≤ r ∧ r < m ∧ Stroke p m r q := by
  simpa using resilient (E := ∅) (s := s) (t := t) hi (fun x _ => h₁ x) (fun x _ => h₂ x) hm

/-- Taking the oriented coordinates x and -1-x gives both terminal
sides of the same two cuts, with no symmetry assumption on the order. -/
theorem two_sides (hi : Function.Injective p) (h₁ : At p s (128*m)) (h₂ : At p t (1024*m))
    (hm : 0 < m) (left : Bool) :
    let v := if left then (fun x : ℤ => p (-1-x)) else p
    ∃ (q : ℤ) (S : Finset ℤ), q ∈ menu ∧ m ≤ 136*(S.card:ℤ) ∧
      ∀ r ∈ S, 0 ≤ r ∧ r < m ∧ Stroke v m r q := by
  cases left
  · exact parallel hi h₁ h₂ hm
  · change ∃ (q : ℤ) (S : Finset ℤ), q ∈ menu ∧ m ≤ 136*(S.card:ℤ) ∧
      ∀ r ∈ S, 0 ≤ r ∧ r < m ∧ Stroke (fun x => p (-1-x)) m r q
    apply parallel (s := s) (t := t) _ _ _ hm
    · exact fun x y he => by have := hi he; omega
    · intro x
      change p (-1-x) < s ↔ _
      rw [h₁]
      omega
    · intro x
      change p (-1-x) < t ↔ _
      rw [h₂]
      omega

end Erdos195.Hinge.Octave
