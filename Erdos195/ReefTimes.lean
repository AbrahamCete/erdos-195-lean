import Erdos195.ReefPath

/-! # Going back to the original two clocks -/

namespace Erdos195.Reef
open RayMerge Surge

/-- These two clocks need not agree across rays. A hit tests only
three times on the same side of zero. -/
def both (A B : Ray) : Ranking :=
  fun x => if 0 ≤ x then A x.toNat else B (-1-x).toNat

variable {p : Ranking} {A B : Ray}

private theorem cofinal (ha : Function.Injective A) (T : ℕ) : ∃ n, T ≤ A n := by
  obtain ⟨b,hb⟩ := Beacon.prior (clock_inj ha) (2*T)
  have := hb b.toNat (by omega)
  rw [clock_eq] at this
  exact ⟨b.toNat,by omega⟩

theorem later (ha : Function.Injective A) (hb : Function.Injective B)
    (ht : Same A (right p) ∧ Same B (left p)) (T : ℕ) :
    ∃ S : ℕ, ∀ x, S ≤ p x → T ≤ both A B x := by
  obtain ⟨i,hi⟩ := cofinal ha T
  obtain ⟨j,hj⟩ := cofinal hb T
  refine ⟨max (right p i) (left p j),fun x hx => ?_⟩
  unfold both
  split
  · rename_i h
    apply hi.trans
    have hu := (le_max_left _ _).trans hx
    apply (ht.1.le_iff i x.toNat).mpr
    unfold right
    rwa [Int.toNat_of_nonneg h]
  · rename_i h
    apply hj.trans
    have hu := (le_max_right _ _).trans hx
    apply (ht.2.le_iff j (-1-x).toNat).mpr
    unfold left
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ -1-x),show -1-(-1-x)=x by omega]

theorem Hit.pull {N j S T : ℕ} {r d y z : ℤ} (h : Hit p N r d z S j y)
    (hd : 0 < d) (ht : Same A (right p) ∧ Same B (left p))
    (hl : ∀ x, S ≤ p x → T ≤ both A B x) : Hit (both A B) N r d z T j y := by
  let x := r+d*y
  let t := d*(z*2^j)
  have hv : 0 < x*z := h.1
  refine ⟨h.1,h.2.1,hl _ h.2.2.1,?_⟩
  change Tide.Desc (both A B) x t
  have hw : Tide.Desc p x t := h.2.2.2
  rcases mul_pos_iff.mp hv with ⟨hx,hz⟩|⟨hx,hz⟩
  · have hh : 0 < t := by unfold t;positivity
    have eq (b c : ℤ) (hb : 0 ≤ b) (hc : 0 ≤ c) : both A B b < both A B c ↔ p b < p c := by
      simp only [both,ite_eq_left hb,ite_eq_left hc,ht.1 _ _,right,Int.toNat_of_nonneg hb,Int.toNat_of_nonneg hc]
    exact ⟨(eq _ _ (by omega) (by omega)).mpr hw.1,(eq _ _ (by omega) hx.le).mpr hw.2⟩
  have hh : t < 0 := mul_neg_of_pos_of_neg hd (mul_neg_of_neg_of_pos hz (by positivity))
  have eq (b c : ℤ) (hb : b < 0) (hc : c < 0) : both A B b < both A B c ↔ p b < p c := by
    simp only [both,ite_eq_right (not_le.mpr hb),ite_eq_right (not_le.mpr hc),ht.2 _ _,left,
      Int.toNat_of_nonneg (by omega : 0 ≤ -1-b),Int.toNat_of_nonneg (by omega : 0 ≤ -1-c),
      show -1-(-1-b)=b by omega,show -1-(-1-c)=c by omega]
  exact ⟨(eq _ _ (by omega) (by omega)).mpr hw.1,(eq _ _ (by omega) hx).mpr hw.2⟩

end Erdos195.Reef
