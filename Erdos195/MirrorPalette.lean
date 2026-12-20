import Erdos195.MirrorPower

/-!
# An adaptive spatial partition

Refine the dyadic modulus until the seed occupies enough residue
classes. The count can at most double at each refinement. Unlike the
modulus itself, the number of classes has a useful uniform bound.
-/

open Finset

namespace Erdos195.Mirror

def palette (S : Finset ℤ) (d : ℤ) := S.image (fun x => x%d)
def tones (S : Finset ℤ) (d : ℤ) := S.image (fun b => (2*b)%d)

variable {E : Finset ℤ} {d x y : ℤ} {m : ℕ}

theorem palette_step (E : Finset ℤ) (hd : 0 < d) :
    #(palette E (d*2)) ≤ 2*#(palette E d) := by
  let V := Ico (0:ℤ) 2 ×ˢ palette E d
  have hh : #(palette E (d*2)) ≤ #V := by
    apply card_le_card_of_injOn (fun z => (z/d,z%d))
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have hl := Int.emod_nonneg x (show d*2 ≠ 0 by omega)
      have hu := Int.emod_lt_of_pos x (show 0 < d*2 by omega)
      refine mem_product.mpr ⟨mem_Ico.mpr
        ⟨Int.ediv_nonneg hl hd.le,Int.ediv_lt_of_lt_mul hd (by omega)⟩,?_⟩
      change x%(d*2)%d ∈ palette E d
      rw [Int.emod_emod_of_dvd _ (dvd_mul_right _ _)]
      exact mem_image_of_mem _ hx
    · intro a _ b _ he
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      have h := Int.emod_add_mul_ediv a d
      rw [h1,h2] at h
      exact h.symm.trans (Int.emod_add_mul_ediv b d)
  simpa only [V,card_product,Int.card_Ico,sub_zero,show (2:ℤ).toNat = 2 by decide] using hh

private theorem resolves (E : Finset ℤ) (hn : E.Nonempty) :
    ∃ i : ℕ, #(palette E (2^i)) = #E := by
  obtain ⟨x,_,hx⟩ := exists_max_image E Int.natAbs hn
  let i := 2*x.natAbs
  have ht := Nat.lt_pow_self (n := i) (a := 2) (by decide)
  refine ⟨i,card_image_iff.mpr ?_⟩
  intro a ha b hb he
  have hd := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
  have hc : (a-b).natAbs < ((2:ℤ)^i).natAbs := by
    rw [Int.natAbs_pow,show (2:ℤ).natAbs = 2 by decide]
    have := hx a ha
    have := hx b hb
    unfold i at *
    omega
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hc)

/-- The modulus is chosen from the seed alone, not the ranking. -/
theorem adaptive (hm : 0 < m) (he : 8*m ≤ #E) :
    ∃ d : ℤ, 0 < d ∧ 8*m ≤ #(palette E d) ∧ #(palette E d) ≤ 16*m := by
  have h : ∃ i : ℕ, 8*m ≤ #(palette E (2^i)) := by
    obtain ⟨i,hi⟩ := resolves E (card_pos.mp (by omega))
    exact ⟨i,by rwa [hi]⟩
  have h0 := Nat.find_spec h
  refine ⟨2^(Nat.find h),by positivity,h0,?_⟩
  cases hi : Nat.find h with
  | zero =>
    rw [pow_zero]
    have sub : palette E 1 ⊆ {0} := by
      intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      simp
    have hh := card_le_card sub
    rw [card_singleton] at hh
    omega
  | succ i =>
    have hlo := Nat.find_min h (m := i) (by omega)
    rw [pow_succ]
    have := palette_step E (show 0 < (2:ℤ)^i by positivity)
    omega

end Erdos195.Mirror
