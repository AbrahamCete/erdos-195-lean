import Erdos195.PivotOrbit
import Erdos195.FiniteColours

/-!
# Uniform offsets and a repeated matrix

The number of possible mixed comparison matrices is finite. We use a
uniform interval for the offset labels consisting of the old/new flags
and the entire order of each individual slice.
-/

namespace Erdos195.Pivot

open Finset

abbrev Columns (h : ℕ) := ↥(Finset.Icc (-(h:ℤ)) (h:ℤ))

abbrev Matrix := Columns 59 → Columns 59 → Bool

abbrev Paint := (Columns 295 → Bool) × Matrix

def colour (p : Ranking) (n T : ℕ) (u : ℕ) : Paint :=
  (fun i => decide (p (i.val*T+u) < n),
    fun i j => decide (p (i.val*T+u) < p (j.val*T+u)))

def compareAt (p : Ranking) (T : ℕ) (u v : ℤ) : Matrix :=
  fun i j => decide (p (i.val*T+u) < p (j.val*T+v))

def Repeats (D : ℕ) := ∀ f : ℕ → Matrix,
  ∃ l r, l < r ∧ r ≤ D ∧ f r = f l

private theorem repeats : ∃ D, Repeats D := by
  classical
  let := Fintype.ofFinite Matrix
  let d := Fintype.card Matrix
  refine ⟨d,fun f => ?_⟩
  by_contra hn
  have hi : Function.Injective (fun i : Fin (d+1) => f i) := by
    intro i j he
    change f i = f j at he
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (hn ⟨_,_,h,Nat.le_of_lt_succ j.isLt,he.symm⟩).elim
    · exact Fin.ext h
    · exact (hn ⟨_,_,h,Nat.le_of_lt_succ i.isLt,he⟩).elim
  have h := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin] at h
  exact Nat.not_succ_le_self d h

/-- Two offsets with a long progression of identical labels in both
directions, measured in units of their difference. -/
structure Stroke (p : Ranking) (n W T D : ℕ) (A B : ℤ) where
  S : Set ℤ
  range : ∀ u ∈ S, 0 ≤ u ∧ u < W
  line : ∀ j : ℤ, j.natAbs ≤ 2*3^D → B+j*(A-B) ∈ S
  status : ∀ i : ℤ, i.natAbs ≤ 295 → ∀ u ∈ S, p (i*T+u) < n ↔ p (i*T+B) < n
  aligned : ∀ i j : ℤ, i.natAbs ≤ 59 → j.natAbs ≤ 59 → ∀ u ∈ S,
    p (i*T+u) < p (j*T+u) ↔ p (i*T+B) < p (j*T+B)

variable {p : Ranking} {n W T D : ℕ} {A B : ℤ}

private theorem of_pass (S : Set ℤ) (hs : ∀ u ∈ S, 0 ≤ u ∧ u < W)
    (h : ∀ x ∈ S, ∀ y ∈ S, colour p n T x.toNat = colour p n T y.toNat)
    (hl : ∀ j : ℤ, j.natAbs ≤ 2*3^D → B+j*(A-B) ∈ S) :
    Nonempty (Stroke p n W T D A B) := by
  have hb : B ∈ S := by simpa using hl 0 (Nat.zero_le _)
  have he (u) (hu : u ∈ S) := h u hu B hb
  refine ⟨⟨S,hs,hl,?_,?_⟩⟩
  · intro i hi u hu
    let x : Columns 295 := ⟨i,mem_Icc.mpr (by omega)⟩
    have H := congrArg (fun c : Paint => c.1 x) (he u hu)
    simpa [colour,x,Int.toNat_of_nonneg (hs _ hu).1,Int.toNat_of_nonneg (hs _ hb).1] using H
  · intro i j hi hj u hu
    let x : Columns 59 := ⟨i,mem_Icc.mpr (by omega)⟩
    let y : Columns 59 := ⟨j,mem_Icc.mpr (by omega)⟩
    have H := congrArg (fun c : Paint => c.2 x y) (he u hu)
    simpa [colour,x,y,Int.toNat_of_nonneg (hs _ hu).1,Int.toNat_of_nonneg (hs _ hb).1] using H

theorem strokes : ∃ W D : ℕ, 0 < W ∧ Repeats D ∧ ∀ (p : Ranking) (n T : ℕ),
    ∃ A B : ℤ, A ≠ B ∧ (A-B).natAbs ≤ W ∧
      Nonempty (Stroke p n W T D A B) ∧ Nonempty (Stroke p n W T D B A) := by
  obtain ⟨D,hD⟩ := repeats
  let H := 2*3^D
  obtain ⟨W,hW⟩ := Barrage.colour_interval (2*H+2) Paint
  obtain ⟨_,_,_,hp,hq,_⟩ := hW (colour (fun _ => 0) 0 0)
  refine ⟨W,D,by omega,hD,?_⟩
  intro p n T
  obtain ⟨a,d,c,hd,hdW,hw⟩ := hW (colour p n T)
  let S := {u : ℤ | 0 ≤ u ∧ u < W ∧ colour p n T u.toNat = c}
  let B : ℤ := a+(d:ℤ)*H
  let A : ℤ := B+d
  have hs : ∀ u ∈ S, 0 ≤ u ∧ u < W := fun _ h => ⟨h.1,h.2.1⟩
  have hf : ∀ x ∈ S, ∀ y ∈ S, colour p n T x.toNat = colour p n T y.toNat :=
    fun _ hx _ hy => hx.2.2.trans hy.2.2.symm
  have hrun (i : ℤ) (hi : 0 ≤ i) (hj : i < ↑(2*H+2 : ℕ)) :
      (a:ℤ) + (d:ℤ)*i ∈ S := by
    obtain ⟨hb,hc⟩ := hw _ ((Int.toNat_lt hi).mpr hj)
    rw [show (a:ℤ)+(d:ℤ)*i = ↑(a+d*i.toNat : ℕ) by
      rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hi]]
    exact ⟨by omega,by omega,by simpa only [Int.toNat_natCast] using hc⟩
  refine ⟨A,B,by unfold A; omega,by unfold A; omega,of_pass S hs hf ?_,of_pass S hs hf ?_⟩
  · intro j hj
    rw [show B+j*(A-B) = (a:ℤ)+(d:ℤ)*((H:ℤ)+j) by unfold A B; ring]
    apply hrun <;> unfold H <;> omega
  · intro j hj
    rw [show A+j*(B-A) = (a:ℤ)+(d:ℤ)*((H:ℤ)+1-j) by unfold A B; ring]
    apply hrun <;> unfold H <;> omega

end Erdos195.Pivot
