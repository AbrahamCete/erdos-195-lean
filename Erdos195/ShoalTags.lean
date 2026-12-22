import Erdos195.RillCover
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Projecting occupied columns into a thinner row

Only one tag per residue class is needed, however many times that
residue occurs in the forbidden local configuration.
-/

namespace Erdos195.Shoal
open Finset

abbrev Tags := ℕ → Finset ℤ

def volume (B : Tags) (k : ℕ) := ∑ i ∈ range (k+1), (B i).card

private def group (s f : ℤ) (i : ℕ) (b : ℤ) :=
  (Ico 0 f).image fun t => (b-s+2^i*t)/f

def pull (B : Tags) (s f : ℤ) : Tags := fun i => (B i).biUnion (group s f i)

def marks (B : Tags) (s f : ℤ) (k : ℕ) :=
  (range (k+1)).biUnion (pull B s f)

variable {s f b a r : ℤ} {i j k : ℕ} {B : Tags}

theorem pull_size (hf : 0 < f) : volume (pull B s f) k ≤ f.toNat*volume B k := by
  unfold volume pull
  rw [mul_sum]
  refine sum_le_sum fun i _ => Finset.card_biUnion_le.trans ?_
  have h (b : ℤ) : (group s f i b).card ≤ f.toNat :=
    card_image_le.trans (by rw [Int.card_Ico];omega)
  simpa only [smul_eq_mul,Nat.mul_comm] using
    sum_le_card_nsmul (B i) (fun b => (group s f i b).card) f.toNat (fun b _ => h b)

theorem marks_size (hf : 0 < f) : (marks B s f k).card ≤ f.toNat*volume B k :=
  card_biUnion_le.trans (pull_size hf)

theorem pulled (hf : 0 < f) (hi : i ≤ j) (hb : b ∈ B j)
    (he : 2^j ∣ s+f*r+f*2^i*a-b) :
    ∃ x ∈ pull B s f j, (2:ℤ)^i ∣ x-r := by
  obtain ⟨z,hz⟩ := he
  obtain ⟨g,hg⟩ := pow_dvd_pow (2:ℤ) hi
  let x := r+2^i*(a-g*(z/f))
  refine ⟨x,mem_biUnion.mpr ⟨b,hb,?_⟩,
    ⟨a-g*(z/f),by unfold x;ring⟩⟩
  apply mem_image.mpr
  refine ⟨z%f,mem_Ico.mpr ⟨Int.emod_nonneg _ hf.ne',Int.emod_lt_of_pos _ hf⟩,?_⟩
  have hm : b-s+2^j*(z%f) = f*x := by
    rw [show z%f=z-f*(z/f) by linarith [Int.emod_add_mul_ediv z f]]
    unfold x
    rw [hg] at hz ⊢
    linarith
  rw [hm,Int.mul_ediv_cancel_left _ hf.ne']

theorem marked (hf : 0 < f) (hi : i ≤ j) (hj : j ≤ k) (hb : b ∈ B j)
    (he : 2^j ∣ s+f*r+f*2^i*a-b) :
    ∃ x ∈ marks B s f k, (2:ℤ)^i ∣ x-r := by
  obtain ⟨x,hx,hx'⟩ := pulled hf hi hb he
  exact ⟨x,mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),hx⟩,hx'⟩

end Erdos195.Shoal
