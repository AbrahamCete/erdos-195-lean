import Erdos195.RunCell

/-! # A ternary recurrence for the number of simple chronological cuts -/

open Finset

namespace Erdos195.Runs

def toll : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _+1, 0 => 1
  | j+1, k+1 => 2*toll j (k+1) + 4*toll j k + 6

variable {p : Ranking} {M : Finset ℤ} {s : Bool} {a b : ℤ} {k : ℕ}

theorem split_card (M : Finset ℤ) (a t b : ℤ) (hat : a ≤ t) (htb : t ≤ b) :
    #(part M a b) = #(part M a t) + #(part M t b) := by
  have he : part M a b = part M a t ∪ part M t b := by
    ext x
    simp only [mem_part,mem_union]
    aesop (add safe (by omega))
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hy
  have := mem_part.mp hx
  have := mem_part.mp hy
  omega

theorem part_all (hm : Marked p a b s k M) : part M a b = M := by
  ext x
  exact mem_part.trans ⟨fun h => h.1, fun h => ⟨h,(hm x h).1,(hm x h).2.1⟩⟩

theorem width (M : Finset ℤ) (a b : ℤ) : #(part M a b) ≤ (b-a).toNat := by
  rw [← Int.card_Ico]
  apply card_le_card
  intro x hx
  exact mem_Ico.mpr (mem_part.mp hx).2

private theorem cells (hp : Function.Injective p) (h4 : FourFree p)
    {D C B : ℕ} (ih : Bound p (k+1) D C) (ih' : Bound p k D B)
    (hm : Marked p a b s (k+1) M)
    (t : ℤ) (ht : 0 < t) (hd : t ≤ D) (hh : a+3*t < b) :
    #(part M a (a+3*t)) ≤ 2*C+4*B+3 := by
  have low (x : ℤ) (hl : a ≤ x) (hr : x+t < b) : #(part M x (x+t)) ≤ C :=
    ih (by omega) (hm.sub hl hr.le)
  have pay (x : ℤ) (hl : a ≤ x) (hr : x+t < b)
      (ho : p x < p (x+t) ↔ s = true) : #(part M x (x+t)) ≤ 4*B+3 :=
    opposed hp ih' hm hl hr (by omega) (by omega) ho
  have l0 := low a le_rfl (by omega)
  have l1 := low (a+t) (by omega) (by omega)
  have l2 := low (a+2*t) (by omega) (by omega)
  have p0 := pay a le_rfl (by omega)
  have p1 := pay (a+t) (by omega) (by omega)
  have p2 := pay (a+2*t) (by omega) (by omega)
  rw [show a+t+t = a+2*t by omega] at l1 p1
  rw [show a+2*t+t = a+3*t by omega] at l2 p2
  rw [split_card M a (a+t) _ (by omega) (by omega),
    split_card M (a+t) (a+2*t) _ (by omega) (by omega)]
  have he : p a ≠ p (a+t) := hp.ne (by omega)
  have hf : p (a+t) ≠ p (a+2*t) := hp.ne (by omega)
  have hg : p (a+2*t) ≠ p (a+3*t) := hp.ne (by omega)
  cases s
  · have no := h4 a (a+t)
    rw [show 2*(a+t)-a = a+2*t by omega, show 3*(a+t)-2*a = a+3*t by omega] at no
    simp only [Bool.false_eq_true,iff_false] at p0 p1 p2
    by_cases h0 : p a < p (a+t)
    · by_cases h1 : p (a+t) < p (a+2*t)
      · have := p2 (no h0 h1); omega
      · have := p1 h1; omega
    · have := p0 h0; omega
  · have no := h4 (a+3*t) (a+2*t)
    rw [show 2*(a+2*t)-(a+3*t) = a+t by omega,
      show 3*(a+2*t)-2*(a+3*t) = a by omega] at no
    simp only [iff_true] at p0 p1 p2
    by_cases h0 : p a < p (a+t)
    · have := p0 h0; omega
    by_cases h1 : p (a+t) < p (a+2*t)
    · have := p1 h1; omega
    have := p2 (lt_of_le_of_ne (le_of_not_gt (no · (by omega) (by omega))) hg)
    omega

/-- At each branch one of the three children must use a smaller
alternation allowance. `p` need not enumerate the ranks consecutively. -/
theorem growth (hp : Function.Injective p) (h4 : FourFree p) (j k : ℕ) :
    Bound p k ((3^j:ℕ):ℤ) (toll j k) := by
  induction j generalizing k with
  | zero =>
    intro a b s M h hm
    have := width M a b
    rw [part_all hm] at this
    norm_num [toll] at h ⊢
    omega
  | succ j ih =>
    cases k with
    | zero =>
      intro a b s M _ hm
      simpa [toll] using hm.zero hp
    | succ k =>
      intro a b s M h hm
      rw [toll]
      have ht := width M a b
      rw [part_all hm] at ht
      by_cases hs : b-a ≤ 3
      · omega
      let d := (b-a-1)/3
      have hd : 0 < d := by unfold d; omega
      have hu : d ≤ ((3^j:ℕ):ℤ) := by
        rw [pow_succ,Nat.cast_mul] at h
        unfold d
        omega
      have hv : a+3*d < b := by unfold d; omega
      have l := cells hp h4 (ih (k+1)) (ih k) hm d hd hu hv
      have r := width M (a+3*d) b
      have he := split_card M a (a+3*d) b (by omega) hv.le
      rw [part_all hm] at he
      unfold d at *
      omega

end Erdos195.Runs
