import Erdos195.Dilation
import Erdos195.Sharp

/-! # The exact symmetric padding for end dilation -/

namespace Erdos195.Direction

namespace Test

def w : List ℤ :=
  [-55, -7, -39, -23, -31, -15, -47, -51, -35, -3, -19, -43, -11, -27, -25, -9, -41, -33, -17, -21,
   -53, -5, -13, -49, -37, -45, -29, -14, -46, -30, -54, 2, -22, -50, -6, -38, -34, -2, -18, -26,
   -10, -42, 4, 12, 8, 24, -36, 28, 16, -28, -32, -48, -52, -44, -40, 20, 44, 52, 48, 36,
   32, 56, 3, -16, -12, -24, -20, -4, -8, 40, 0, 22, 38, 46, 6, 14, 54, 30, 26, 34,
   50, 42, 10, 18, 58, 35, 19, 51, 27, 11, 43, 15, 23, 39, 47, 31, -1, 7, 37, 55,
   53, 45, 13, 17, 5, 25, 21, 29, 41, 33, 1, 9, 57, 49]

def rank := Radius.fromWord w

def R : RelationZ := fun x y => rank x < rank y

theorem line : Line R := by
  refine ⟨fun h => LT.lt.asymm h, fun h₁ h₂ => lt_trans h₁ h₂, ?_⟩
  exact fun h => lt_or_gt_of_ne ((Radius.fromWord_inj w).ne h)

private theorem covers (x : ℤ) (hx : -55 ≤ x) (hu : x ≤ 58) : x ∈ w := by
  have hall : ∀ i ∈ List.range 114, (i:ℤ)-55 ∈ w := by decide +kernel
  simpa [show ((x+55).toNat : ℤ) = x+55 by omega] using
    hall (x+55).toNat (List.mem_range.mpr (by omega))

set_option maxHeartbeats 6400000 in
private theorem fall : ∀ a ∈ w, ∀ b ∈ w, b < a → -55 ≤ 2*b-a →
    rank a < rank b → rank b < rank (2*b-a) → False := by decide +kernel

set_option maxHeartbeats 6400000 in
private theorem rise : ∀ a ∈ w, ∀ b ∈ w, a < b → 3*b-2*a ≤ 58 →
    rank a < rank b → rank b < rank (2*b-a) → rank (2*b-a) < rank (3*b-2*a) → False := by
  decide +kernel

theorem band : Band R 55 := by
  refine ⟨line,?_,?_⟩
  · rintro a b c hl hu hb rfl
    exact fall a (covers a (by omega) (by omega)) b (covers b (by omega) (by omega))
      hb (by omega)
  · rintro a b c d hl hu hb rfl rfl
    exact rise a (covers a (by omega) (by omega)) b (covers b (by omega) (by omega))
      hb (by omega)

end Test

/-- At symmetric padding 55 end dilation still fails; it holds from 56 on. -/
theorem sharp_dilation :
    IsGreatest {n : ℕ | ∃ R : RelationZ, Band R n ∧ R 3 0 ∧ R 0 1} 55 := by
  refine ⟨⟨Test.R, Test.band, ?_, ?_⟩, ?_⟩
  · change Test.rank 3 < Test.rank 0
    decide +kernel
  · change Test.rank 0 < Test.rank 1
    decide +kernel
  rintro n ⟨R,h,h₃,h₀⟩
  by_contra hn
  apply impossible ⟨R,⟨h.toLine,?_,?_⟩,h₀,h₃⟩
  · exact fun a b c hl hu => h.falling a b c (by omega) (by omega)
  · exact fun a b c d hl hu => h.rising a b c d (by omega) (by omega)

end Erdos195.Direction
