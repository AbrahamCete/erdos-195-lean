import Erdos195.MirrorLocal
import Erdos195.MirrorDensity

/-! # The uniform quota, for every origin and every modulus -/

open Finset

namespace Erdos195.Mirror

open Runs

variable {p : Ranking} {B W : Finset ℤ} {O N m : ℕ}

/-- Uniform in W, with no density or timing hypothesis on W. Outside
the stated exception either all earlier reference points lack a mirror,
or more than m do. -/
theorem all_or_many_window (hp : Function.Injective p) (h4 : FourFree p)
    (ht : During p O N B)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hr : ∀ b ∈ B, #(loss (earlier p W b) b) < #(earlier p W b))
    (hm : 6 ≤ m) (hn : 3^(256*m) ≤ N) :
    m*#B ≤ 5*N := by
  let A := B.filter (fun b => #(earlier p W b) ≤ m)
  have sub : A ⊆ B := filter_subset _ _
  have h1 : #A ≤ m^2 := small (p := p) (W := W)
    (fun _ hw => (mem_filter.mp hw).2) (fun _ hw => hr _ (sub hw))
  have h2 : m*#(B \ A) ≤ 4*N := by
    refine few_window hp h4 (ht.sub sdiff_subset) ?_
      (fun _ hw => hl _ (mem_sdiff.mp hw).1) hm hn
    intro b hb
    obtain ⟨h,h'⟩ := mem_sdiff.mp hb
    exact lt_of_not_ge fun he => h' (mem_filter.mpr ⟨h,he⟩)
  have h3 : m*#A ≤ N := by
    have := poly_window hn
    nlinarith only [this,Nat.mul_le_mul_left m h1,show 0 ≤ m by omega,sq_nonneg m]
  rw [← card_sdiff_add_card_eq_card sub, mul_add]
  omega


/-- Either there are many arms at the centre or the supply of earlier eligible
points is so small that every one of them supplies a triple. -/
theorem one_residue_window {r d h : ℤ} {B : Finset ℤ} (hp : Function.Injective p) (h4 : FourFree p)
    (ht : During p O N B) (hd : ∀ b ∈ B, d ∣ b-r)
    (hl : ∀ b ∈ B, #(arms hp d h b) ≤ m)
    (hr : ∀ b ∈ B, #(arms hp d h b) < #(candidates hp d h b))
    (hm : 6 ≤ m) (hn : 3^(256*m) ≤ N) : m*#B ≤ 5*N := by
  apply all_or_many_window (W := sample hp (O+N) d h r) hp h4 ht _ _ hm hn
  · intro b hb
    rw [sample_eq hp (ht b hb).2 (hd b hb),loss_eq]
    exact hl b hb
  · intro b hb
    rw [sample_eq hp (ht b hb).2 (hd b hb),loss_eq]
    exact hr b hb


theorem quota_window {d : ℕ} (hp : Function.Injective p) (h4 : FourFree p) (hd : 0 < d)
    (h : ℤ) (O : ℕ) (hm : 6 ≤ m) (hn : 3^(256*m) ≤ N) :
    m*#(missed hp (O+N) d m h \ old hp O) ≤ d*(5*N) := by
  let M := missed hp (O+N) d m h \ old hp O
  let F (i : ℕ) := M.filter (fun b => (d:ℤ) ∣ b-i)
  have cov (b : ℤ) (hb : b ∈ M) : ∃ i ∈ range d, b ∈ F i := by
    have hl := Int.emod_nonneg b (show (d:ℤ) ≠ 0 by omega)
    have hu := Int.emod_lt_of_pos b (show (0:ℤ) < d by omega)
    exact ⟨(b%d).toNat,mem_range.mpr (by omega),mem_filter.mpr
      ⟨hb,by rw [Int.toNat_of_nonneg hl];exact Int.dvd_self_sub_emod⟩⟩
  have bound (i : ℕ) (_ : i ∈ range d) : m*#(F i) ≤ 5*N := by
    have hm' (b : ℤ) (hb : b ∈ F i) :=
      mem_filter.mp (show b ∈ missed hp (O+N) d m h from
        (mem_sdiff.mp (mem_filter.mp hb).1).1)
    have ht : During p O N (F i) := by
      intro b hb
      have hh := (mem_sdiff.mp (mem_filter.mp hb).1).2
      exact ⟨le_of_not_gt (fun h => hh (mem_old.mpr h)),mem_old.mp (hm' b hb).1⟩
    exact one_residue_window (d := d) (h := h) (r := i) hp h4 ht
      (fun _ hb => (mem_filter.mp hb).2) (fun b hb => (hm' b hb).2.1)
      (fun b hb => (hm' b hb).2.2) hm hn
  simpa only [card_range] using union_price F cov bound

end Erdos195.Mirror
