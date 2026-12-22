import Erdos195.SurfFund

/-! # The finite probability of an unmasked transition between two rows -/

namespace Erdos195.Surf
open Erdos195.Span Finset Flare Rill

variable {b n i h : ℕ} {C : ℝ} {Z : Stop} {A : ℤ → Prop} {p : Ranking}
  {T : ℕ} {s : ℤ}

theorem frac_ex {ι : Type} (k : ℕ) (s : Finset ι) (P : ι → ℤ → Prop) :
    frac k (fun x => ∃ j ∈ s, P j x) ≤ ∑ j ∈ s, frac k (P j) := by
  unfold frac
  rw [←avg_sum]
  apply avg_mono
  intro x _
  have hn (j : ι) (_ : j ∈ s) : 0 ≤ flag (P j) x := by unfold flag;split <;> norm_num
  rw [flag];split
  · next he =>
    obtain ⟨j,hj,hx⟩ := he
    exact (show (1:ℝ) ≤ flag (P j) x by rw [flag,ite_eq_left hx]).trans
      (single_le_sum hn hj)
  exact sum_nonneg hn

theorem loss_shift (Z : Stop) (b h : ℕ) (C : ℝ) (s : ℤ) (i : ℕ) :
    loss b h C (Z.pull s 1) i = loss b h C Z i := by
  simp only [loss,extra,hit,Stop.shift]

def Pass (p : Ranking) (Z : Stop) (T i : ℕ) (s r : ℤ) :=
  let x := s+(r-s)%8^i
  ¬ Z.mark (3*i) x ∧ T ≤ p x ∧ p (x+8^i) < T

theorem pass_period (p : Ranking) (Z : Stop) (T i : ℕ) (s : ℤ) :
    Period (Pass p Z T i s) (3*i) := by
  intro x y he
  have hh : (x-s)%8^i=(y-s)%8^i := by
    refine Int.modEq_iff_dvd.mpr ?_
    rw [show y-s-(x-s)=-(x-y) by ring,←radix]
    exact dvd_neg.mpr he
  unfold Pass;rw [hh];exact id

theorem Plan.pass (v : Plan b h C) (hp : Function.Injective p) (h4 : FourFree p)
    (w : Veil p Z 0 (3*n) h) (hi : i ≤ n) (hs : 0 ≤ s) (T : ℕ) :
    frac (3*n) (Pass p Z T i s) ≤ loss b h C Z i := by
  have hh : Period (Pass p Z T i s) (3*i) := pass_period p Z T i s
  rw [Period.repeat hh (Nat.mul_le_mul_left 3 hi),← Period.shift hh s,←loss_shift Z b h C s]
  let q := lane p s 1
  let A (x : ℤ) := x ∈ row (8^i) ∧ ¬(Z.pull s 1).mark (3*i) x ∧
    T ≤ q x ∧ q (8^i+x) < T
  have hv : Veil q (Z.pull s 1) 0 (3*i) h := (w.shrink (Nat.mul_le_mul_left 3 hi)).pull
    (by decide) le_rfl (by rw [one_mul]) (by omega)
  have hg : Gain (Earlier q) (8^i) A := by
    refine ⟨fun h => mem_row.mp h.1,?_⟩
    intro x y hx hy
    exact not_lt_of_ge (hy.2.2.2.le.trans hx.2.2.1)
  apply le_trans _ (v.count (laneInj hp s (by decide)) (laneFree h4 s 1)
    hv hg (fun _ hx => hx.2.1))
  apply frac_mono
  intro x hx ht
  rw [radix] at hx
  obtain ⟨hl,hu⟩ := mem_row.mp hx
  simp only [Pass,add_sub_cancel_left,Int.emod_eq_of_lt hl hu] at ht
  refine ⟨hx,?_,?_,?_⟩
  · simpa only [Stop.pull_mark,one_mul] using ht.1
  · simpa only [q,lane,one_mul] using ht.2.1
  simpa only [q,lane,one_mul,add_comm (8^i:ℤ),←add_assoc] using ht.2.2

end Erdos195.Surf
