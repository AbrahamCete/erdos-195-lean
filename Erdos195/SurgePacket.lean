import Erdos195.SurgePrice
import Erdos195.TidePack
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Concentrating the starts, stride, direction and residue at once -/

namespace Erdos195.Surge
open Tide Chord Beacon Finset

/-- A packet at stride 4·2^j. Its starts may be packed into a very short
interval and at the same time separated by many strides. -/
structure Packet (p : Ranking) (X : ℤ) (j u : ℕ) (E : Finset ℤ) : Prop where
  size : 2^u < E.card
  window : ∀ x ∈ E, X ≤ x ∧ x ≤ 2*X
  narrow : ∀ x ∈ E, ∀ y ∈ E, 2^u*(y-x) ≤ X
  pinned : ∃ r : ℤ, ∀ x ∈ E, x%(2^(j+4+u)) = r
  direction : Tide.Mono p (2^(j+2)) E

theorem Packet.disjoint {p : Ranking} {X : ℤ} {j u : ℕ} {E : Finset ℤ}
    (h : Packet p X j u E) : DisjointAt (2^(j+2)) E := by
  obtain ⟨r,hr⟩ := h.pinned
  intro x hx y hy he
  have hd : (2:ℤ)^(j+4+u) ∣ y-x :=
    Int.modEq_iff_dvd.mp ((hr x hx).trans (hr y hy).symm)
  have hl := Int.le_of_dvd (by omega) hd
  have hm := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega : j+2+2 ≤ j+4+u)
  rw [pow_add _ (j+2) 2] at hm
  have : (0:ℤ) < 2^(j+2) := by positivity
  norm_num at hm
  omega

/-- Retain a large fiber when at most the prescribed number of bits are read. -/
theorem slice (A : Finset ℤ) (f : ℤ → ℤ) (m u : ℕ)
    (hf : ∀ x ∈ A, 0 ≤ f x ∧ f x < 2^m) (ha : 2^(m+u) ≤ A.card) :
    ∃ B ⊆ A, 2^u ≤ B.card ∧ ∃ r : ℤ, ∀ x ∈ B, f x = r := by
  let R := Ico (0:ℤ) (2^m)
  have he : R.card = 2^m := by
    simp only [R,Int.card_Ico,sub_zero]
    rw [show (2:ℤ)^m = ((2^m:ℕ):ℤ) by push_cast; rfl,Int.toNat_natCast]
  have hi (x : ℤ) (hx : x ∈ A) : f x ∈ R := mem_Ico.mpr (hf x hx)
  have h₀ : R.Nonempty := ⟨0,mem_Ico.mpr ⟨le_rfl,by positivity⟩⟩
  have h₁ : R.card • ((2:ℕ)^u) ≤ (A.card : ℕ) := by
    rw [he,smul_eq_mul,← pow_add]; exact ha
  obtain ⟨r,_,h⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hi h₀ h₁
  exact ⟨_,filter_subset _ _,h,r,fun x hx => (mem_filter.mp hx).2⟩

private theorem narrow (A : Finset ℤ) (X : ℤ) (u : ℕ)
    (hx : 0 < X) (ha : ∀ t ∈ A, X ≤ t ∧ t ≤ 2*X)
    (hs : 2^(u+1+(u+2)) ≤ A.card) :
    ∃ B ⊆ A, 2^(u+2) ≤ B.card ∧ ∀ x ∈ B, ∀ y ∈ B, 2^u*(y-x) ≤ X := by
  let f (z : ℤ) := (2^u*(z-X))/X
  have hf (x : ℤ) (h : x ∈ A) : 0 ≤ f x ∧ f x < 2^(u+1) := by
    obtain ⟨hl,hu⟩ := ha x h
    refine ⟨Int.ediv_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hl)) hx.le,?_⟩
    apply (Int.ediv_lt_iff_lt_mul hx).mpr
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (show x-X ≤ X by omega) (by positivity : (0:ℤ) ≤ 2^u)
    linarith [show (0:ℤ) < 2^u * X by positivity]
  obtain ⟨B,hb,hc,r,hr⟩ := slice A f _ _ hf hs
  refine ⟨B,hb,hc,fun x h₁ y h₂ => ?_⟩
  have hl : r*X ≤ 2^u*(x-X) := by
    rw [← hr x h₁]
    exact Int.ediv_mul_le _ hx.ne'
  have hu : 2^u*(y-X) < (r+1)*X :=
    (Int.ediv_lt_iff_lt_mul hx).mp ((hr y h₂).trans_lt (by omega))
  linarith

def allowance (a : ℕ → ℕ) (j : ℕ) := j + 7 + 3*a j

theorem Cheap.allowance {a : ℕ → ℕ} (h : Cheap a) : Cheap (Surge.allowance a) := by
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
    (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have h₂ := summable_geometric_two.mul_left 7
  have h₃ := Summable.mul_left (3:ℝ) h
  apply ((h₁.add h₂).add h₃).congr
  intro j
  simp only [Surge.allowance,pow_one,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,
    div_pow,one_pow]
  ring

/-- The factor 3 in the exponent buys the packet, a finer residue and
a thinner window. This extraction uses only injectivity, not avoidance. -/
theorem pack {p : Ranking} (hp : Function.Injective p) (a : ℕ → ℕ) (X : ℤ)
    (hx : 0 < X) (j : ℕ)
    (hs : 2^(allowance a j) ≤ ((Board.mk p X (2*X)).starts (2^(j+2))).card) :
    ∃ E, Packet p X j (a j) E := by
  let w := Board.mk p X (2*X)
  let A := w.starts (2^(j+2))
  let m := j+4+a j
  have hf (x : ℤ) (_ : x ∈ A) : 0 ≤ x%(2^m) ∧ x%(2^m) < 2^m :=
    ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩
  have he : allowance a j = m+(a j+1+(a j+2)) := by unfold allowance m; omega
  rw [he] at hs
  obtain ⟨B,hb,hc,r,hr⟩ := slice A (· % (2^m)) m _ hf hs
  obtain ⟨F,hF,hs',hl⟩ := narrow B X (a j) hx
    (fun x hx => ((Board.mem _ _ _).mp (hb hx)).1) hc
  obtain ⟨E,hE,hm,hu⟩ := select_turns hp F
    (fun x hx => ((Board.mem _ _ _).mp (hb (hF hx))).2) (by positivity : (0:ℤ) < 2^(j+2))
  have hs₀ : 2^(a j) < E.card := by
    rw [pow_add] at hs'
    have : 0 < (2:ℕ)^(a j) := by positivity
    norm_num at hs'
    omega
  exact ⟨E,hs₀,fun _ h => ((Board.mem _ _ _).mp (hb (hF (hE h)))).1,
    fun x ha y hy => hl x (hE ha) y (hE hy),⟨r,fun x ha => hr x (hF (hE ha))⟩,hm⟩

end Erdos195.Surge
