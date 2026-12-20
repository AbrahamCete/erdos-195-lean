import Erdos195.FloodScale

/-!
# Many offences in distinct residues with one common stride

At depth j there are at most 4X/2^j possible multipliers.
Choosing the most frequent loses precisely this factor. Distinct
residues force the entire progressions to be pairwise disjoint.
-/

namespace Erdos195.Flood
open Tide Finset

def Separated (j : ℕ) (E : Finset ℤ) := ∀ x ∈ E, ∀ y ∈ E,
  x%(2^j) = y%(2^j) → x = y

def Tiles (w : Board) (j : ℕ) (t : ℤ) (E : Finset ℤ) :=
  0 < t ∧ t%128 ≠ 0 ∧ Separated j E ∧ ∀ x ∈ E, Offence w x (2^j*t)

theorem Separated.apart {j : ℕ} {E : Finset ℤ} (h : Separated j E) {x y : ℤ}
    (hx : x ∈ E) (hy : y ∈ E) (hne : x ≠ y) (t i l : ℤ) :
    x+2^j*t*i ≠ y+2^j*t*l := by
  intro he
  rw [mul_assoc,mul_assoc] at he
  apply hne
  apply h x hx y hy
  rw [← Int.add_mul_emod_self_left x (2^j) (t*i),he,Int.add_mul_emod_self_left]

private theorem fibre {α : Type} [Fintype α] (T : Finset ℤ)
    (f : α → ℤ) (hf : ∀ i, f i ∈ T) (hi : Nonempty α) :
    ∃ t : ℤ, ∃ E : Finset α, E.Nonempty ∧ (∀ i ∈ E, f i = t) ∧
      Fintype.card α ≤ T.card*E.card := by
  obtain ⟨i⟩ := hi
  let c (t : ℤ) := (univ.filter (fun i => f i = t)).card
  obtain ⟨t,_,h⟩ := exists_max_image T c ⟨f i,hf i⟩
  have he : Fintype.card α ≤ T.card*c t := by
    rw [← card_univ,card_eq_sum_card_fiberwise (f := f) (t := T) (fun i _ => hf i)]
    simpa only [smul_eq_mul] using sum_le_card_nsmul _ _ _ h
  refine ⟨t,univ.filter (fun i => f i = t),?_,fun i hi => (mem_filter.mp hi).2,he⟩
  apply card_pos.mp
  have hp := Fintype.card_pos_iff.mpr (show Nonempty α from ⟨i⟩)
  by_contra! hbad
  have h₀ : c t = 0 := Nat.eq_zero_of_le_zero hbad
  rw [h₀,mul_zero] at he
  omega

theorem bunch (p : Ranking) (X j : ℕ) (h : 0 < (spots (octave p X) j).card) :
    ∃ (t : ℤ) (E : Finset ℤ), Tiles (octave p X) j t E ∧
      2^j*(spots (octave p X) j).card ≤ 4*X*E.card := by
  let w := octave p X
  have hw (i : spots w j) := witness i.property
  choose x f hf₀ hf₁ hf₂ hf₃ using fun i => (hw i).2.2
  have hx (i : spots w j) : (x i)%(2^j) = i := by
    have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (hf₂ i))
    exact he.trans (Int.emod_eq_of_lt (hw i).1 (hw i).2.1)
  have hinj : Function.Injective x := by
    intro i l he
    apply Subtype.ext
    rw [← hx i,he,hx l]
  let T := Icc 1 (↑(4*X/2^j:ℕ) : ℤ)
  have ht (i : spots w j) : f i ∈ T := by
    have hh := hf₃ i
    have hp := hf₀ i
    have hd : 0 < (2:ℤ)^j*f i := by positivity
    simp only [Offence,w,octave] at hh
    have hc : (f i).toNat * 2^j ≤ 4*X := by
      have hh' : f i * 2^j ≤ 4*(X:ℤ) := by rw [mul_comm]; omega
      have he : ((f i).toNat:ℤ)*2^j ≤ 4*(X:ℤ) := by rwa [Int.toNat_of_nonneg hp.le]
      exact_mod_cast he
    have := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^j)).mpr hc
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨i,hi⟩ := card_pos.mp h
  obtain ⟨t,A,ha,ha',hc⟩ := fibre T f ht ⟨⟨i,hi⟩⟩
  obtain ⟨i,hi⟩ := ha
  have he := ha' i hi
  refine ⟨t,A.image x,⟨he ▸ hf₀ i,he ▸ hf₁ i,?_,?_⟩,?_⟩
  · intro y hy z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨l,_,rfl⟩ := mem_image.mp hz
    rw [hx,hx]
    exact fun e => congrArg x (Subtype.ext e)
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    rw [← ha' i hi]
    exact hf₃ i
  · rw [card_image_of_injective _ hinj]
    rw [Fintype.card_coe] at hc
    have he : T.card = 4*X/2^j := by unfold T; rw [Int.card_Icc,add_sub_cancel_right,Int.toNat_natCast]
    rw [he] at hc
    apply (Nat.mul_le_mul_left (2^j) hc).trans
    rw [← mul_assoc,mul_comm (2^j)]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

theorem burst (p : Ranking) (X m : ℕ) (h : 0 < pressure (octave p X) m) :
    ∃ j < m, pressure (octave p X) m < 4*2^j ∧
      ∃ (t : ℤ) (E : Finset ℤ), Tiles (octave p X) j t E ∧
        (pressure (octave p X) m)^2 < 64*X*E.card := by
  obtain ⟨j,hj,hp,hq⟩ := scale _ _ h
  have hc : 0 < (spots (octave p X) j).card := by
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero ht,mul_zero,mul_zero] at hq; omega
  obtain ⟨t,E,h₀,h₁⟩ := bunch p X j hc
  refine ⟨j,hj,hp,t,E,h₀,hq.trans_le ?_⟩
  exact (Nat.mul_le_mul_left 16 h₁).trans_eq (by ring)

end Erdos195.Flood
