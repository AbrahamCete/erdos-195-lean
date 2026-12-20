import Erdos195.SwapCertificate
import Erdos195.Sharp

/-! # Exact cost of freeing the tail order from the binary restriction -/

namespace Erdos195

theorem swap_radius_lower {p : Ranking} {n : ℕ} (hi : Function.Injective p)
    (hf : FirstTwo p) (hc : Covers p n 2) (ht : TripleCompletion p n) :
    ∃ x : ℤ, p x < n ∧ 37 ≤ x.natAbs := by
  obtain ⟨e,he⟩ := ht.test hi
  by_contra hn
  apply SwapRadius.impossible ⟨⟨p,n,hi,he.1,hf,hc,?_,by decide⟩,e,he⟩
  exact fun x hx => le_of_not_gt (fun h => hn ⟨x,h,hx⟩)

namespace SwapRadius

open Radius (fromWord fromWord_old fromWord_inj)

def word : List ℤ := [0,1,3,2,-7,-5,-2,-1,-37]

def e : Preference := fun j r =>
  if j < 2 then 1
  else if r = (-17:ℤ)%2^j then 1-((-17:ℤ)/2^j)%2
  else if r = (-27:ℤ)%2^j then ((-27:ℤ)/2^j)%2
  else if j = 5 ∧ r = 27 then 0 else 1

abbrev p := fromWord word

def Check (a b : ℤ) : Prop :=
  let c := 2*b-a
  let d := 3*b-2*a
  p a < p b →
    (p b < p c → p c < word.length → p d < p c) ∧
    (word.length ≤ p c → word.length ≤ p d →
      ¬ (p (3*d-2*c) < p (2*d-c) ∧ p (2*d-c) < word.length) ∧
      ((c = -17 ∧ d = -27) ∨ ∃ k ∈ List.range 9,
        (∀ j ∈ List.range k, key e d j = key e c j) ∧ key e d k < key e c k))

instance (a b : ℤ) : Decidable (Check a b) := by
  unfold Check
  infer_instance

set_option maxHeartbeats 3200000 in
theorem verified : ∀ a ∈ word, ∀ b ∈ word, Check a b := by decide +kernel

theorem classify {x y : ℤ} (h : Demand p word.length x y) :
    ¬ Demand p word.length y x ∧ ((x = -17 ∧ y = -27) ∨ code e y < code e x) := by
  obtain ⟨hab,hb,hx,hy⟩ := h
  have hc := (verified _ (fromWord_old.mp (hab.trans hb)) _ (fromWord_old.mp hb) hab).2
  rw [show 2*(2*x-y)-(3*x-2*y) = x by ring,show 3*(2*x-y)-2*(3*x-2*y) = y by ring] at hc
  obtain ⟨hrev,hbit⟩ := hc hx hy
  refine ⟨fun h => hrev ⟨h.1,h.2.1⟩,hbit.imp_right ?_⟩
  rintro ⟨k,_,hl,hk⟩
  exact ⟨k,fun j hj => hl j (List.mem_range.mpr hj),hk⟩

theorem invert {x y : ℤ} (h : Inversion p word.length e x y) : x = -17 ∧ y = -27 :=
  (classify h.1).2.resolve_right (lt_asymm h.2)

theorem low_test : FiniteSwaps p word.length 9 e := by
  refine ⟨?_,fun _ _ h => (classify h).1,?_,?_⟩
  · intro a b hab hbc hc
    exact (verified _ (fromWord_old.mp (hab.trans (hbc.trans hc)))
      _ (fromWord_old.mp (hbc.trans hc)) hab).1 hbc hc
  · intro x y z hxy hyz
    have := invert hxy
    have := invert hyz
    omega
  · intro x y h
    obtain ⟨rfl,rfl⟩ := invert h
    refine ⟨by decide +kernel,1,by decide,⟨?_,by decide +kernel⟩,?_⟩
    · intro j hj
      rw [show j = 0 by omega]
      decide +kernel
    · intro j hj hj'
      rcases show j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem word_tail : TripleCompletion p word.length := by
  apply (finite_triple_completion_iff (fromWord_inj word)
    (fits_of_radius (B := 37) (K := 9) ?_ (by decide))).mpr ⟨e,low_test⟩
  have hw : ∀ a ∈ word, Int.natAbs a ≤ 37 := by decide
  exact fun a ha => hw a (fromWord_old.mp ha)

theorem word_first : FirstTwo p := by
  refine ⟨by decide, ?_⟩
  intro x hx hx'
  have he : p 1 = 1 := by decide
  rw [he]
  by_cases hm : x ∈ word
  · simp only [p,fromWord,hm,↓reduceIte]
    unfold word
    rw [List.idxOf_cons_ne _ (Ne.symm hx), List.idxOf_cons_ne _ (Ne.symm hx')]
    omega
  · have := le_of_not_gt (mt fromWord_old.mp hm)
    have : word.length = 9 := by decide
    unfold p
    omega

theorem word_cover : Covers p word.length 2 := by
  intro x hx
  have : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

theorem word_bound : Within p word.length 37 := by
  intro x hx
  have h : ∀ y ∈ word, Int.natAbs y ≤ 37 := by decide
  exact le_of_not_gt (fun he => not_le_of_gt hx (h x (fromWord_old.mp he)))

end SwapRadius

/-- Without binary ordering of the tail, but still excluding all triples
there, the sharp radius for the same coverage problem drops from 57 to 37. -/
theorem sharp_swap_radius :
    IsLeast {r : ℕ | ∃ (p : Ranking) (n : ℕ), Function.Injective p ∧ FirstTwo p ∧
      Covers p n 2 ∧ TripleCompletion p n ∧ Within p n r} 37 := by
  constructor
  · exact ⟨_,_,Radius.fromWord_inj _,SwapRadius.word_first,SwapRadius.word_cover,
      SwapRadius.word_tail,SwapRadius.word_bound⟩
  · rintro r ⟨p,n,hi,hf,hc,hs,hw⟩
    obtain ⟨x,hx,hx'⟩ := swap_radius_lower hi hf hc hs
    exact hx'.trans (le_of_not_gt (fun h => not_lt_of_ge (hw x h) hx))

end Erdos195
