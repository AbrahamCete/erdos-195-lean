import Erdos195.BridgeEdge
import Erdos195.InterpolateDirection
import Erdos195.LineSplice

/-!
# A finite corridor can be continued with the same window size

Only a strip of fixed width at the right boundary is used for
interpolation. Splicing keeps every comparison on the original left
half-line, even comparisons at distances much larger than the padding.
-/

namespace Erdos195.Direction.Window

variable {R S : RelationZ} {L H A B x y t g : ℤ}

private theorem import_order (w : Window R L H) (h : Line S)
    (e : ∀ i j, L ≤ i → i ≤ H → L ≤ j → j ≤ H → (R i j ↔ S i j)) :
    Window S L H := by
  refine ⟨h,?_,?_⟩
  · intro a d ha hd hb p q
    exact w.falling a d ha hd hb
      ((e _ _ (by omega) hb (by omega) (by omega)).mpr p)
      ((e _ _ (by omega) (by omega) ha (by omega)).mpr q)
  · intro a d ha hd hb p q r
    exact w.rising a d ha hd hb
      ((e _ _ ha (by omega) (by omega) (by omega)).mpr p)
      ((e _ _ (by omega) (by omega) (by omega) (by omega)).mpr q)
      ((e _ _ (by omega) (by omega) (by omega) hb).mpr r)

private theorem agree_on (w : Window R L H) (hab : A ≤ B)
    (hl : L ≤ A-120000*(B-A)) (hr : A+120001*(B-A) ≤ H) :
    ∃ S : RelationZ, Directional S ∧
      ∀ i j, A ≤ i → i ≤ B → A ≤ j → j ≤ B → (R i j ↔ S i j) := by
  have hw : Broad (fun i j => R (A+i) (A+j)) (B-A) := by
    simpa [Broad] using w.affine A (by decide : (0:ℤ) < 1)
      (A := -120000*(B-A)) (B := 120001*(B-A)) (by omega) (by omega)
  have ex := interpolate (R := fun i j => R (A+i) (A+j)) (B-A).toNat
  rw [Int.toNat_of_nonneg (by omega)] at ex
  obtain ⟨S,hs,hm⟩ := ex hw
  refine ⟨fun i j => S (i-A) (j-A),⟨hs.toLine.pull (s := fun i => i-A)
    (fun _ _ h => sub_left_inj.mp h),?_,?_⟩,?_⟩
  · intro a d hd
    simpa only [show a-A+2*d = a+2*d-A by omega,
      show a-A+d = a+d-A by omega] using hs.falling (a-A) d hd
  · intro a d hd
    simpa only [show a-A+3*d = a+3*d-A by omega,show a-A+2*d = a+2*d-A by omega,
      show a-A+d = a+d-A by omega] using hs.rising (a-A) d hd
  · intro i j hi hi' hj hj'
    simpa using hm (i-A) (j-A) (by omega) (by omega) (by omega) (by omega)

/-- Give the finite order an arbitrary right tail with *local*
directional constraints. The seam is roughly two window radii across. -/
theorem continue_right (w : Window R L H) (ht : 0 < t)
    (hl : L ≤ x-56000*t) (hxy : x ≤ y) (hu : y+28000000000*t ≤ H) :
    ∃ S : RelationZ, Corridor S x t ∧ ∀ i j, i ≤ y → j ≤ y → (R i j ↔ S i j) := by
  -- Put the overlap far enough inside the disposable right margin.
  let A := y+13440000000*t
  let B := A+112000*t
  obtain ⟨P,hP,hE⟩ := w.agree_on (A := A) (B := B) (by unfold B; omega)
    (by unfold B A; omega) (by unfold B A; omega)
  obtain ⟨S,hS,h₁,h₂⟩ := w.toLine.splice hP.toLine hE
  refine ⟨S,⟨hS,ht,?_⟩,fun i j hi hj => h₁ i j (by unfold B A; omega) (by unfold B A; omega)⟩
  intro z hz
  by_cases hb : z+56000*t ≤ B
  · have ww := w.restrict (show L ≤ z-56000*t by omega)
      (show z+56000*t ≤ H by unfold B A at hb; omega)
    exact ww.import_order hS (fun i j _ hi _ hj => h₁ i j (by omega) (by omega))
  · have hw : Window P (z-56000*t) (z+56000*t) :=
      ⟨hP.toLine,fun u d _ hd _ => hP.falling u d hd,fun u d _ hd _ => hP.rising u d hd⟩
    unfold B at hb
    exact hw.import_order hS (fun i j hi _ hj _ => h₂ i j (by omega) (by omega))

end Erdos195.Direction.Window
