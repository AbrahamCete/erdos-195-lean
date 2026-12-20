import Erdos195.Rigidity
import Erdos195.Packing

/-!
# An enumeration of all integers with quantitatively sparse exceptions

The union of the first and fourth terms of the ordered fours is spaced.
Independently, the symmetric set of steps is spaced. In either set, at
magnitude at least 2^(2^n), distinct values differ by at least n·2^n/8192.
All these statements hold in one enumeration with separated finite
islands and no ordered five. The exception sets really are infinite:
each island carries a complete grid of pairs starting ordered fours.
-/

namespace Erdos195
namespace Thin

open Island

private def schedule (T : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 100+T
  | i+1 => let k := schedule T g i
           k + 1 + 10000*peak k + g (100*peak k)

theorem plan_exists (T : ℕ) (g : ℕ → ℕ) : ∃ p : Plan, p.Ordinary ∧ T < p.K 0 ∧
    ∀ i, 100*p.limit i + g (100*p.limit i) < p.K (i+1) := by
  let p : Plan := {
    K := schedule T g
    big := by
      intro i
      induction i with
      | zero => rw [schedule]; omega
      | succ i ih => rw [schedule]; omega
    clock := fun _ => standard _
    next := by
      intro i
      change 10000 * peak (schedule T g i) < schedule T g (i+1)
      conv => rhs; rw [schedule]
      omega }
  refine ⟨p,fun _ _ => rfl,?_,?_⟩
  · change T < 100+T
    omega
  · intro i
    change 100*peak (schedule T g i) + g (100*peak (schedule T g i)) < schedule T g (i+1)
    conv => rhs; rw [schedule]
    omega

/-- All combinations of the two indicated arithmetic progressions
    form the first pair of an ordered four. -/
def Grid (f : ℕ ≃ ℤ) (i L U : ℕ) := ∃ A B P : ℤ, 0 < P ∧ ∀ u v : ℕ, u ≤ i → v ≤ i →
  let a := orient i (A+u*P)
  let b := orient i (B+v*P)
  Four f a b ∧ Cage L U a b

structure Profile (T : ℕ) (g : ℕ → ℕ) (f : ℕ ≃ ℤ) (L U : ℕ → ℕ)
    (Q : Set ℤ → Prop := Spaced) : Prop where
  start : T < L 0
  gap : ∀ i, L i ≤ U i ∧ U i+g (U i) < L (i+1)
  cages : ∀ a b, Four f a b → ∃ i, Cage (L i) (U i) a b
  endpoints : Q (ends f)
  differences : Q (steps f)
  no_fifth : ∀ a b, Four f a b → f.symm (4*b-3*a) < f.symm (3*b-2*a)
  grids : ∀ i, Grid f i (L i) (U i)

variable {T : ℕ} {g : ℕ → ℕ} {f : ℕ ≃ ℤ} {L U : ℕ → ℕ}

namespace Profile

theorem zero (h : Profile T g f L U) : ZeroBanach (ends f ∪ steps f) :=
  h.endpoints.zero.union h.differences.zero

variable {Q : Set ℤ → Prop} (h : Profile T g f L U Q)
include h

theorem no_five (k : ℕ) (hk : 5 ≤ k) : ¬ HasMonotoneAP f k := by
  rintro ⟨l,hap,hp⟩
  obtain ⟨hl, a, d, he⟩ := signed_ap hap
  rw [List.length_map] at hl
  have ht (i j : ℕ) (hij : i < j) (hj : j ≤ 4) :
      f.symm (a+i*d) < f.symm (a+j*d) := by
    rw [← he i (by simp; omega), ← he j (by simp; omega), List.getElem_map, List.getElem_map,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact List.pairwise_iff_getElem.mp hp i j (by omega) (by omega) hij
  have h₁ := ht 0 1 (by decide) (by decide)
  have h₂ := ht 1 2 (by decide) (by decide)
  have h₃ := ht 2 3 (by decide) (by decide)
  have h₄ := ht 3 4 (by decide) (by decide)
  norm_num at h₁ h₂ h₃ h₄
  have hu := h.no_fifth a (a+d) (by
    unfold Four
    rw [show 2*(a+d)-a = a+2*d by omega,show 3*(a+d)-2*a = a+3*d by omega]
    exact ⟨h₁,h₂,h₃⟩)
  rw [show 4*(a+d)-3*a = a+4*d by omega,show 3*(a+d)-2*a = a+3*d by omega] at hu
  exact lt_asymm hu h₄

theorem left_mono : StrictMono L := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := h.gap i
  omega

theorem central {x : ℤ} (hx : x.natAbs ≤ T) : x ∉ ends f := by
  rintro ⟨a,b,hw,he⟩
  obtain ⟨i,hc⟩ := h.cages _ _ hw
  have ht := (hc.1 x (by rcases he with rfl | rfl <;> simp [Points])).1
  exact (h.start.trans_le ((h.left_mono.monotone (Nat.zero_le i)).trans ht)).not_ge hx

theorem occurs (R : ℕ) : ∃ a b, Four f a b ∧ R ≤ a.natAbs ∧ R ≤ (b-a).natAbs := by
  obtain ⟨A,B,P,_,hg⟩ := h.grids R
  obtain ⟨hw,hc⟩ := hg 0 0 (Nat.zero_le _) (Nat.zero_le _)
  exact ⟨_,_,hw,(h.left_mono.id_le R).trans (hc.1 _ (by simp [Points])).1,
    (h.left_mono.id_le R).trans hc.2.1.1⟩

end Profile

theorem delete_ends {S : Set ℤ} (hs : Sᶜ.Infinite) (he : ends f ⊆ S) :
    ∃ z : ℕ → ℤ, Function.Injective z ∧ Set.range z = Sᶜ ∧
      StrictMono (f.symm ∘ z) ∧ ¬ HasMonotoneAP z 4 := by
  let B := f.symm '' Sᶜ
  let : Infinite B := (Set.Infinite.image f.symm.injective.injOn hs).to_subtype
  let e := Nat.Subtype.orderIsoOfNat B
  let z (i : ℕ) := f (e i).val
  have hm : StrictMono (f.symm ∘ z) := by
    intro i j hij
    simpa only [Function.comp_apply,z,Equiv.symm_apply_apply] using
      (show (e i).val < (e j).val from e.strictMono hij)
  have hr : Set.range z = Sᶜ := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨y,hy,he⟩ := (e i).property
      unfold z
      rwa [← he,Equiv.apply_symm_apply]
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective ⟨f.symm x,⟨x,hx,rfl⟩⟩
      exact ⟨i,by simp [z,hi]⟩
  refine ⟨z,fun _ _ h => hm.injective (congrArg f.symm h),hr,hm,?_⟩
  rintro ⟨l,⟨a,d,hw⟩,hp⟩
  have hl : l.length = 4 := by
    rcases hw with hw | hw <;> simpa using congrArg List.length hw
  obtain ⟨i,j,k,m,rfl⟩ := List.length_eq_four.mp hl
  have h₁ : i < j := List.pairwise_iff_getElem.mp hp 0 1 (by simp) (by simp) (by decide)
  have h₂ : j < k := List.pairwise_iff_getElem.mp hp 1 2 (by simp) (by simp) (by decide)
  have h₃ : k < m := List.pairwise_iff_getElem.mp hp 2 3 (by simp) (by simp) (by decide)
  have heq : 2*z j-z i = z k ∧ 3*z j-2*z i = z m := by
    rcases hw with hw | hw <;> norm_num [List.range_succ] at hw <;> omega
  have hfour : Four f (z i) (z j) := by
    unfold Four
    rw [heq.1,heq.2]
    exact ⟨hm h₁,hm h₂,hm h₃⟩
  have hi : z i ∈ Sᶜ := hr ▸ (show z i ∈ Set.range z from ⟨i,rfl⟩)
  exact hi (he ⟨_,_,hfour,.inl rfl⟩)

theorem deletion {S : Set ℤ} (hs : Spaced S) (he : ends f ⊆ S) :
    ∃ z : ℕ → ℤ, Function.Injective z ∧ Set.range z = Sᶜ ∧
      StrictMono (f.symm ∘ z) ∧ ¬ HasMonotoneAP z 4 := delete_ends hs.infinite_compl he

end Thin

open Thin in
/-- Simultaneous quantitative restrictions on the exception sets of a
    single permutation of *all* integers. The grids certify non-vacuity. -/
theorem thin_exceptions (T : ℕ) (g : ℕ → ℕ) :
    ∃ (f : ℕ ≃ ℤ) (L U : ℕ → ℕ), Profile T g f L U := by
  obtain ⟨p,hs,hp,hg⟩ := plan_exists T g
  obtain ⟨f,hf⟩ := p.realize
  refine ⟨f,p.K,fun i => 100*p.limit i,hp,fun i => ⟨?_,hg i⟩,
    fun _ _ h => ⟨_,hf.cage h⟩,hf.thin_ends hs,hf.thin_steps hs,fun _ _ h => hf.no_fifth h,?_⟩
  · have := p.limit_large i
    omega
  · intro i
    obtain ⟨A,B,P,hP,h⟩ := p.grid i hs
    refine ⟨A,B,P,hP,?_⟩
    intro u v hu hv
    have hw := h u v hu hv
    have ht := hw.down hf.remix ((hf _ _).mpr hw.order)
    have hc := hf.cage ht
    rw [show p.stage (Island.orient i (B+v*P)) = i from hw.now.2] at hc
    exact ⟨ht,hc⟩

open Thin in
/-- Delete a set with gaps at least of order log X log log X. The remaining
    integers have a four-free enumeration, with any given central interval
    retained. This is a deletion theorem, not a four-free order on ℤ. -/
theorem sparse_deletion (T : ℕ) :
    ∃ (S : Set ℤ) (z : ℕ → ℤ), Spaced S ∧ ZeroBanach S ∧
      (∀ x : ℤ, x.natAbs ≤ T → x ∉ S) ∧ Function.Injective z ∧
      Set.range z = Sᶜ ∧ ¬ HasMonotoneAP z 4 := by
  obtain ⟨f,_,_,hp⟩ := thin_exceptions T (fun _ => 0)
  obtain ⟨z,hi,hr,_,h⟩ := deletion (f := f) hp.endpoints (Set.Subset.refl _)
  exact ⟨ends f,z,hp.endpoints,hp.endpoints.zero,fun _ hx => hp.central hx,hi,hr,h⟩

end Erdos195
