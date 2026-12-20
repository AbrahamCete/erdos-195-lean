import Erdos195.WakeLocal

/-! # Charging a start at most four times over a set of octaves -/

namespace Erdos195.Wake
open Tide Finset Chord Beacon

noncomputable section

def points (p : Ranking) (I : Finset ℕ) (j : ℕ) :=
  I.biUnion fun k => (octave p (2^k)).starts (2^j)

def load (p : Ranking) (I : Finset ℕ) (n : ℕ) :=
  ∑ j ∈ range n, ((points p I j).card:ℝ) / 2^j

variable {p : Ranking} {I : Finset ℕ} {k l j : ℕ} {x : ℤ}

theorem mem_points :
    x ∈ points p I j ↔ (∃ k ∈ I, (2:ℤ)^k ≤ x ∧ x ≤ 9*2^k) ∧ Turn p (2^j) x := by
  simp only [points,mem_biUnion,Board.mem,octave,Band,Nat.cast_pow,Nat.cast_ofNat]
  constructor
  · rintro ⟨k,hk,hx,ht⟩; exact ⟨⟨k,hk,hx⟩,ht⟩
  · rintro ⟨⟨k,hk,hx⟩,ht⟩; exact ⟨k,hk,hx,ht⟩

private theorem close (a : x ∈ (octave p (2^k)).starts (2^j))
    (b : x ∈ (octave p (2^l)).starts (2^j)) : k < l+4 := by
  by_contra! h
  have ha := ((Board.mem ..).mp a).1.1
  have hb := ((Board.mem ..).mp b).1.2
  simp only [octave,Nat.cast_pow,Nat.cast_ofNat] at ha hb
  have he := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) h
  rw [pow_add] at he
  have : (0:ℤ) < 2^l := by positivity
  linarith

theorem overlap (p : Ranking) (I : Finset ℕ) (j : ℕ) :
    ∑ k ∈ I, ((octave p (2^k)).starts (2^j)).card ≤ 4*(points p I j).card := by
  let A (k : ℕ) := (octave p (2^k)).starts (2^j)
  change ∑ k ∈ I, (A k).card ≤ _
  rw [← card_sigma,← card_range 4,← card_product]
  apply card_le_card_of_injOn (fun a => (a.1%4,a.2))
  · rintro ⟨k,x⟩ h
    obtain ⟨hk,hx⟩ := mem_sigma.mp h
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
      mem_biUnion.mpr ⟨k,hk,hx⟩⟩
  · rintro ⟨k,x⟩ h ⟨l,y⟩ h' e
    change (k%4,x) = (l%4,y) at e
    obtain ⟨he,rfl⟩ := Prod.mk.inj e
    have a : x ∈ A k := (mem_sigma.mp h).2
    have b : x ∈ A l := (mem_sigma.mp h').2
    have := close a b
    have := close b a
    rw [show k=l by omega]

theorem total (p : Ranking) (I : Finset ℕ) (n : ℕ) :
    ∑ k ∈ I, scale (octave p (2^k)) n ≤ 4*load p I n := by
  unfold scale weight load
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  simp only [div_eq_mul_inv,← sum_mul,← mul_assoc,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap p I j) (by positivity)

theorem load_nonneg (p : Ranking) (I : Finset ℕ) (n : ℕ) : 0 ≤ load p I n :=
  sum_nonneg fun _ _ => by positivity

end
end Erdos195.Wake
