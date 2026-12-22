import Erdos195.SurfStop

/-! # The stopping budget is additive on every generation -/

namespace Erdos195.Surf
open Erdos195.Span Finset Filter

namespace Stop

variable {Z : Stop} {k i j : ℕ} {a b d m r s x f : ℤ}

theorem size_mono {Y : Stop} (h : ∀ i, Z.share i ≤ Y.share i) :
    Z.size ≤ Y.size := ciSup_le fun i => (h i).trans (Y.share_size i)

theorem split_size (Z : Stop) (k : ℕ) :
    avg k (fun x => (Z.part k x).size) = Z.size := by
  have ht : Tendsto (fun i => avg k fun x => (Z.part k x).share i) atTop
      (nhds (avg k fun x => (Z.part k x).size)) := by
    unfold avg
    exact (tendsto_finsetSum _ (fun x _ => (Z.part k x).tend)).div_const _
  simp_rw [split] at ht
  have hi : Tendsto (fun i => k+i) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_left _ k) tendsto_id
  exact tendsto_nhds_unique ht (Z.tend.comp hi)

theorem split_two (Z : Stop) (k : ℕ) (r : ℤ) :
    (Z.part (k+1) r).size + (Z.part (k+1) (2^k+r)).size = 2*(Z.part k r).size := by
  have hh : row 2 = {0,1} := by ext x;rw [mem_row,mem_insert,mem_singleton];omega
  have ht := (Z.part k r).split_size 1
  simp only [avg,hh,sum_insert (by decide : (0:ℤ) ∉ ({1}:Finset ℤ)),sum_singleton,
    part_more,mul_zero,zero_add,mul_one,pow_one] at ht
  linarith

theorem ext {Y : Stop} (h : ∀ i x, Z.mark i x ↔ Y.mark i x) : Z = Y := by
  cases Z;cases Y;congr;exact funext fun i => funext fun x => propext (h i x)

theorem part_move (h : 2^k ∣ s-r) :
    (Z.part k s).size = (Z.part k r).size := by
  obtain ⟨c,hc⟩ := h
  have he : Z.part k s = (Z.part k r).pull c 1 := by
    apply ext
    intro i x
    simp only [pull_mark,part_mark,one_mul,mul_add];rw [show s=2^k*c+r by omega]
    ring_nf
  rw [he]
  exact le_antisymm (size_mono fun i => ((Z.part k r).shift c i).le)
    (size_mono fun i => ((Z.part k r).shift c i).ge)

theorem flipped (Z : Stop) (k : ℕ) (r : ℤ) :
    (Z.flip.part k r).size = (Z.part k (-r)).size := by
  have he : Z.flip.part k r = (Z.part k (-r)).flip := by
    apply ext
    intro i x
    simp only [part_mark,flip_mark]
    ring_nf
  rw [he]
  exact le_antisymm (size_mono fun i => ((Z.part k (-r)).share_flip i).le)
    (size_mono fun i => ((Z.part k (-r)).share_flip i).ge)

theorem origin (h : Z.mark 0 x) : Z.share 0 = 1 :=
  frac_all fun _ _ => Z.tile _ (by simp) h

theorem open_zero (h : Z.size < 1) (x : ℤ) : ¬ Z.mark 0 x := fun hm =>
  h.not_ge ((Z.origin hm).ge.trans (Z.share_size 0))

end Stop

end Erdos195.Surf
