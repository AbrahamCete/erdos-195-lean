import Erdos195.HingeCertificate
import Erdos195.HingeWide
import Erdos195.Radial

/-!
# Sampling a boundary at an arbitrary integer mesh

An offset in the range [0,d) gives one sample per cell. Every offset
cutting out a forbidden three-block pattern needs a discrepant point
in its own residue. This works even if the exceptional set is chosen
after observing both cuts.
-/

namespace Erdos195.Hinge

/-- On the oriented line, the two predicted initial intervals end
just before 0 and `g`. Only a specified portion of the line is tested. -/
def Match (p : Ranking) (m n : ℕ) (g z : ℤ) : Prop :=
  (p z < m ↔ z < 0) ∧ (p z < n ↔ z < g)

/-- The first b-block point is at s. The previous and next breaks
of the progression are required to straddle 0 and g. -/
def Sample (a b : ℕ) (L g d s : ℤ) : Prop :=
  0 ≤ s ∧ s < d ∧ a*d ≤ L+s ∧ s+(b-1:ℤ)*d < g ∧ g ≤ s+b*d

variable {a b c m n : ℕ} {L g d s : ℤ} {p : Ranking}

theorem charge (hi : Function.Injective p) (hf : FourFree p)
    (h : ¬ Fits a b c) (hs : Sample a b L g d s) :
    ∃ z, -L ≤ z ∧ z % d = s ∧ ¬ Match p m n g z := by
  by_contra! hn
  obtain ⟨hl,hu,ha,h₁,h₂⟩ := hs
  have hd : 0 < d := by omega
  let r := s - a*d
  let u := fun i : ℕ => r + d*i
  have spec (i : ℕ) :
      Match p m n g (u i) ∧ (u i < 0 ↔ i < a) ∧ (u i < g ↔ i < a+b) := by
    have le : -L ≤ u i := by
      have := mul_nonneg hd.le (Int.natCast_nonneg i)
      unfold u r
      omega
    have hm : u i % d = s := by
      rw [show u i = s + ((i:ℤ)-a)*d by unfold u r; ring, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt hl hu
    refine ⟨hn _ le hm, ?_, ?_⟩
    · constructor
      · intro h'
        by_contra he
        have := mul_le_mul_of_nonneg_right (show (a:ℤ) ≤ i by omega) hd.le
        rw [mul_comm (i:ℤ)] at this
        unfold u r at h'
        omega
      · intro h'
        have hh := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ a by omega) hd.le
        rw [add_mul, one_mul, mul_comm (i:ℤ)] at hh
        unfold u r
        omega
    · constructor
      · intro h'
        by_contra he
        have hh := mul_le_mul_of_nonneg_right (show (a:ℤ)+b ≤ i by omega) hd.le
        rw [add_mul, mul_comm (i:ℤ)] at hh
        unfold u r at h'
        omega
      · intro h'
        have hh := mul_le_mul_of_nonneg_right (show (i:ℤ) ≤ a + ((b:ℤ)-1) by omega) hd.le
        rw [add_mul, mul_comm (i:ℤ)] at hh
        unfold u r
        omega
  apply h
  refine ⟨fun i => (p (u i) : ℤ), ?_, ?_, ?_⟩
  · intro i j _ _ he
    have hj := hi (show p (u i) = p (u j) by omega)
    have := mul_left_cancel₀ hd.ne' (add_left_cancel hj)
    omega
  · intro i j _ he
    obtain ⟨⟨si,ti⟩,ui,vi⟩ := spec i
    obtain ⟨⟨sj,tj⟩,uj,vj⟩ := spec j
    unfold First at he
    omega
  intro i j k l _ _ he ht hij hjk hkl
  have hh := affine_fourFree hf r d i j (show p (u i) < p (u j) by omega)
  rw [show 2*(j:ℤ)-i = k by omega, show 3*(j:ℤ)-2*i = l by omega] at hh
  exact hh (show p (u j) < p (u k) by omega) (show p (u k) < p (u l) by omega)

/-- A boundary separation g costs at least floor(g/2) outliers. -/
theorem charges (hi : Function.Injective p) (hf : FourFree p)
    (S : Finset ℤ) (hS : ∀ z, -(24*((g+1)/2)) ≤ z → z ∉ S → Match p m n g z) :
    g ≤ 2*(S.card:ℤ) + 1 := by
  let d := (g+1)/2
  have sub : Finset.Ico (0:ℤ) (g/2) ⊆ S.image (fun z => z % d) := by
    intro i hi'
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi'
    have h : Sample 24 2 (24*d) g d i := by
      norm_num [Sample]
      omega
    obtain ⟨z,hz,he,hb⟩ := charge (m := m) (n := n) hi hf Two.impossible h
    exact Finset.mem_image.mpr ⟨z, by_contra (fun hn => hb (hS z hz hn)), he⟩
  have hh := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Int.card_Ico] at hh
  omega

/-- No large transition can extend the occupied ray by up to three
times its old length. A single additional point is not ruled out. -/
theorem jump (hi : Function.Injective p) (hf : FourFree p)
    (hL : 1024 ≤ L) (hg : 2 ≤ g) (ht : ∀ z, -L ≤ z → Match p m n g z) :
    3*L < g := by
  by_contra hn
  have rule {a b c : ℕ} (h : ¬ Fits a b c) (d s : ℤ) (hs : Sample a b L g d s) :
      False := by
    obtain ⟨z,hz,_,he⟩ := charge (m := m) (n := n) hi hf h hs
    exact he (ht z hz)
  by_cases hu : g ≤ 120
  · let d := g/3+1
    apply rule Two.impossible d (max 0 (g-2*d))
    norm_num [Sample]
    omega
  by_cases hv : g ≤ 1012
  · let d := g/16+1
    apply rule Medium.impossible d (max (16*d-L) (max 0 (g-15*d)))
    norm_num [Sample]
    omega
  let d := g/46+1
  apply rule Wide.impossible d (max (16*d-L) (max 0 (g-45*d)))
  norm_num [Sample]
  omega

end Erdos195.Hinge
