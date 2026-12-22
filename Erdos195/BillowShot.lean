import Erdos195.BillowBins

/-!
# Each alarm supplies a shot, localized in both space and residue

A shot has three distinct sites. Any one of them determines a set
of at most 2^20 m possible sources, independently of the sublattice
spacing h.
-/

namespace Erdos195.Billow

open Finset

variable {p : Ranking} {x h m X a z L u d v H : ℕ}

def marked (u d : ℕ) : Finset ℕ := {u, u+d, u+2*d}

def Arena (X z L v : ℕ) :=
  X ≤ v ∧ v ≤ 10*X ∧ v ≤ z+1048576*L ∧ z ≤ v+1048576*L

def Shot (w : ℕ → ℕ) (X z L u d : ℕ) :=
  0 < d ∧ w u < w (u+d) ∧ w (u+d) < w (u+2*d) ∧
  ∀ v ∈ marked u d, Arena X z L v

def sources (m h v : ℕ) : Finset ℕ :=
  (Icc (-262144*(m:ℤ)) (262144*(m:ℤ))).image fun i : ℤ => ((v:ℤ)-h*i).toNat

theorem sources_card (hm : 0 < m) (h v : ℕ) : (sources m h v).card ≤ 1048576*m := by
  apply le_trans card_image_le
  rw [Int.card_Icc]
  omega

/-- A row pair in the interior, containing the common focus z. -/
structure Frame (X a z L : ℕ) : Prop where
  lower : 2*X ≤ a
  upper : a+2*L ≤ 8*X
  left : a ≤ z
  right : z < a+2*L
  small : 1048576*L ≤ X

theorem Frame.pay (f : Frame X a z L) (ax : a ≤ x) (xe : x < a+L)
    (step : m*h ≤ 2*L) {i : ℤ} (lo : -262144*(m:ℤ) ≤ i)
    (hi : i ≤ 262144*(m:ℤ)) :
    0 ≤ (x:ℤ)+h*i ∧ ∀ v : ℕ, (v:ℤ) = x+h*i →
      Arena X z L v ∧ x ∈ sources m h v := by
  have se : (m:ℤ)*h ≤ 2*L := by exact_mod_cast step
  have h₀ : (0:ℤ) ≤ h := by omega
  have g : -524288*(L:ℤ) ≤ h*i ∧ h*i ≤ 524288*(L:ℤ) := by
    constructor
    · nlinarith only [se,mul_le_mul_of_nonneg_left lo h₀]
    · nlinarith only [se,mul_le_mul_of_nonneg_left hi h₀]
  obtain ⟨_,_,_,_,_⟩ := f
  refine ⟨by omega,fun v eq => ⟨by unfold Arena; omega,?_⟩⟩
  apply mem_image.mpr
  exact ⟨i,mem_Icc.mpr ⟨lo,hi⟩,by omega⟩

theorem Frame.shot (f : Frame X a z L) (ax : a ≤ x) (xe : x < a+L)
    (hh : 0 < h) (step : m*h ≤ 2*L) (s : Sounds p x h m) :
    ∃ q ∈ Icc 1 (262144*m), ∃ u,
      Shot (fun i => p i) X z L u (q*h) ∧ ∀ v ∈ marked u (q*h), x ∈ sources m h v := by
  obtain ⟨i,q,lo,hq,hi,b,c⟩ := s
  obtain ⟨ge,pay⟩ := f.pay ax xe step lo (by omega)
  have pay₁ := (f.pay ax xe step (i := i+q) (by omega) (by omega)).2
  have pay₂ := (f.pay ax xe step (i := i+2*q) (by omega) hi).2
  let u := ((x:ℤ)+h*i).toNat
  have eu : (u:ℤ) = x+h*i := Int.toNat_of_nonneg ge
  have eq : (q.toNat:ℤ) = q := Int.toNat_of_nonneg hq.le
  have eu₁ : (↑(u+q.toNat*h):ℤ) = x+h*(i+q) := by
    push_cast; rw [eu,eq]; ring
  have eu₂ : (↑(u+2*(q.toNat*h)):ℤ) = x+h*(i+2*q) := by
    push_cast; rw [eu,eq]; ring
  have sites : ∀ v ∈ marked u (q.toNat*h), Arena X z L v ∧ x ∈ sources m h v := by
    intro v hv
    simp only [marked,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact pay _ eu
    · exact pay₁ _ eu₁
    · exact pay₂ _ eu₂
  refine ⟨q.toNat,mem_Icc.mpr (by omega),u,
    ⟨Nat.mul_pos (by omega) hh,?_,?_,fun v hv => (sites v hv).1⟩,fun v hv => (sites v hv).2⟩
  · simpa only [eu,eu₁] using (show p (x+h*i) < p (x+h*(i+q)) from b)
  · simpa only [eu₁,eu₂] using (show p (x+h*(i+q)) < p (x+h*(i+2*q)) from c)

end Erdos195.Billow
