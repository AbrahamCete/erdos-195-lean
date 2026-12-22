import Erdos195.AtollRates

/-! # At most five unusable residues at either end of a bridge -/

namespace Erdos195.Atoll
open Rill Flare

variable {N : ℕ} {p : Ranking} {x y l i : ℤ}

private theorem stairs (h : Well p x coin (span N)) (hl : x ≤ l) :
    Ladder Rules (Earlier (lane p l 4)) (N+9) := by
  have hp : strip N ≤ span N := by have := padded N;have := large N;omega
  exact (h.panels hl (by decide : (0:ℤ) < 4) (by decide) hp
    (J := 0) (by decide)).near

private theorem scale {j : ℕ} (hj : j < 4) : 1 ≤ (2:ℤ)^j ∧ (2:ℤ)^j ≤ 8 :=
  ⟨one_le_pow₀ (by decide),pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show j ≤ 3 by omega)⟩

/-- Incoming rises at any of the four scales 4,8,16,32 suffice. -/
theorem front (h : Well p x coin (span N)) (hr : p x < p (x+1))
    (hl : x < l) (hu : l ≤ x+4) (ho : x%2 ≠ l%2) :
    Cover (fun i => 0 ≤ i ∧ i < strip N ∧ ¬ p x < p (l+4*i)) 4 5 := by
  refine Exposed.words (R := Earlier (lane p l 4)) ?_ (stairs h hl.le) (by omega)
  rintro i ⟨hi,hi',ha⟩
  refine ⟨hi,hi',fun j hj he => ?_⟩
  have hm := large N
  have hw := padded N
  obtain ⟨w,_⟩ := h.service le_rfl (by decide : (0:ℤ) < 1)
    (m := span N) (by omega) hm ⟨1,0,by decide,by decide,by decide⟩
    (L := 32) (by decide)
  have := scale hj
  apply ha
  have hh := w.enter (x := 0) (y := l+4*i-x) (g := 4*2^j)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simpa [Earlier,lane] using hr) (by
      simp only [Earlier,lane] at he ⊢
      rw [show x+1*(l+4*i-x-4*2^j)=l+4*(i-2^j) by ring,
        show x+1*(l+4*i-x)=l+4*i by ring]
      exact he)
  simpa only [Earlier,lane,mul_zero,add_zero,one_mul,add_sub_cancel] using hh

/-- Outgoing rises use the same scales. Reverse space and time so
that the count of bare endpoints applies verbatim. -/
theorem back (h : Well p x coin (span N)) (hg : x+4*strip N < y)
    (hr : p (y-2) < p y) :
    Cover (fun i => 0 ≤ i ∧ i < strip N ∧ ¬ p (y-2-4*i) < p y) 4 5 := by
  let l := y-2-4*(strip N-1)
  have hl : x ≤ l := by unfold l;omega
  refine Exposed.words ?_ (stairs h hl).rev (by omega)
  rintro i ⟨hi,hi',ha⟩
  refine ⟨hi,hi',fun j hj he => ?_⟩
  let b := y-2-4*i
  have hb : x ≤ b := by unfold b;omega
  have hm := large N
  have hw := padded N
  obtain ⟨w,_⟩ := h.service hb (by decide : (0:ℤ) < 2)
    (m := span N) (by omega) hm ⟨2,0,by decide,by decide,by decide⟩
    (L := 32) (by decide)
  have := scale hj
  apply ha
  have eq : b+2*(1+2*i) = y := by unfold b;ring
  have hh := w.exit (x := 0) (y := 1+2*i) (g := 2*2^j)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by
      change p (l+4*(strip N-1-i)) < p (l+4*(strip N-1-(i-2^j))) at he
      simp only [Earlier,lane,mul_zero,add_zero,zero_add]
      rw [show l+4*(strip N-1-i)=b by unfold l b;ring,
        show l+4*(strip N-1-(i-2^j))=b+2*(2*2^j) by unfold l b;ring] at he
      exact he)
    (by simp only [Earlier,lane,eq,show b+2*(1+2*i-1)=y-2 by omega];exact hr)
  simpa only [Earlier,lane,mul_zero,add_zero,eq] using hh

end Erdos195.Atoll
