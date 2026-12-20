import Erdos195.Torrents
import Erdos195.Compass
import Erdos195.Pressure

/-!
# Comparing opposed rows via a common landing point

For a fixed choice of t in the row set, a probe of length H+t-a
from the third term lands at precisely the same point as the probe of
length H+t-b from the fourth. All coordinates here are global.
-/

namespace Erdos195.Parallel

open Torrent

def Miss (p : Ranking) (n : ℕ) (R : RelationZ) (M : ℤ)
    (T : ℤ → ℤ → Prop) (h x : ℤ) :=
  -5*M ≤ x ∧ x ≤ 5*M ∧ n ≤ p x ∧ ¬ (Sign R h x ↔ T h x)

structure Forecast (p : Ranking) (n : ℕ) (R : RelationZ) (M H : ℤ)
    (T : ℤ → ℤ → Prop) (Q : ℕ) : Prop extends Sweep M H T where
  few : ∀ h, H-2*M ≤ h → h ≤ H+4*M → Few Q (Miss p n R M T h)

/-- Only constraints forced directly by two old points are used. -/
def Reverses (p : Ranking) (n : ℕ) (R : RelationZ) :=
  ∀ a b, p a < p b → p b < n → n ≤ p (2*b-a) → n ≤ p (3*b-2*a) →
    R (3*b-2*a) (2*b-a)

variable {T : ℤ → ℤ → Prop} {p : Ranking} {n Q : ℕ} {R : RelationZ} {M H : ℤ}

private theorem hit {a b t : ℤ} (hr : Line R) (hd : R (3*b-2*a) (2*b-a))
    (hc : n ≤ p (2*b-a)) (h₄ : n ≤ p (3*b-2*a))
    (ha : -M ≤ a ∧ a ≤ M) (hb : -M ≤ b ∧ b ≤ M)
    (hv : ¬ T (H+(t-b)) (3*b-2*a))
    (hu : T (H+(t-a)) (2*b-a)) :
    Miss p n R M T (H+(t-a)) (2*b-a) ∨ Miss p n R M T (H+(t-b)) (3*b-2*a) := by
  by_cases he : R (2*b-a) (2*b-a+(H+(t-a)))
  · right
    refine ⟨by omega,by omega,h₄,fun h => hv (h.mp ?_)⟩
    unfold Sign
    rw [show 3*b-2*a+(H+(t-b)) = 2*b-a+(H+(t-a)) by omega]
    exact hr.trans hd he
  · exact Or.inl ⟨by omega,by omega,hc,fun h => he (h.mpr hu)⟩

/-- Forecasting each probe length with Q exceptional starts is impossible
once there are products of side length 4Q+2 in both directions. -/
theorem Forecast.impossible (s : Forecast p n R M H T Q)
    (hb : ∀ x, p x < n → -M ≤ x ∧ x ≤ M) (hr : Line R)
    (hd : Reverses p n R) (hc : Clash p n (4*Q+2)) : False := by
  obtain ⟨l,r,hc⟩ := hc
  obtain ⟨j,hj,hj',slow⟩ := s.slow l r
  obtain ⟨_,A,B,hA,hB,he⟩ := hc j hj hj'
  let u := fun x : ℤ => (2:ℤ)^l*x+r
  have hi : Function.Injective u := fun _ _ h =>
    mul_left_cancel₀ (by positivity : (2:ℤ)^l ≠ 0) (add_right_cancel h)
  let C (a b : ℤ) := 2*u b-u a
  let D (a b : ℤ) := 3*u b-2*u a
  let U (a t b : ℤ) := Miss p n R M T (H+(u t-u a)) (C a b)
  let V (a t b : ℤ) := Miss p n R M T (H+(u t-u b)) (D a b)
  have old (a : ℤ) (ha : a ∈ A) (b : ℤ) (hbb : b ∈ B) :
      p (u a) < p (u b) ∧ p (u b) < n ∧ n ≤ p (C a b) ∧ n ≤ p (D a b) := by
    obtain ⟨_,_,_,hab,hbo,hn,hn'⟩ := he _ ha _ hbb
    have h₃ : C a b = u (2*b-a) := by unfold C u; ring
    have h₄ : D a b = u (3*b-2*a) := by unfold D u; ring
    rw [h₃,h₄]
    exact ⟨hab,hbo,hn,hn'⟩
  have ba (a : ℤ) (ha : a ∈ A) : -M ≤ u a ∧ u a ≤ M := by
    obtain ⟨b,hb'⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have h := old a ha b hb'
    exact hb _ (h.1.trans h.2.1)
  have bb (b : ℤ) (hb' : b ∈ B) : -M ≤ u b ∧ u b ≤ M := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact hb _ (old a ha b hb').2.1
  have hu (a : ℤ) (ha : a ∈ A) (t : ℤ) (ht : t ∈ A) :
      Few Q (fun b => b ∈ B ∧ U a t b) := by
    have := ba a ha
    have := ba t ht
    have h := (s.few (H+(u t-u a)) (by omega) (by omega)).preimage (C a)
      (by intro x y heq; unfold C at heq; apply hi; omega)
    exact h.mono (fun _ hx => hx.2)
  have hv (t : ℤ) (ht : t ∈ A) (b : ℤ) (hb' : b ∈ B) :
      Few Q (fun a => a ∈ A ∧ V a t b) := by
    have := ba t ht
    have := bb b hb'
    have h := (s.few (H+(u t-u b)) (by omega) (by omega)).preimage (fun a => D a b)
      (by intro x y heq; dsimp [D] at heq; apply hi; omega)
    exact h.mono (fun _ hx => hx.2)
  have one (a : ℤ) (ha : a ∈ A) (t : ℤ) (ht : t ∈ A) (b : ℤ) (hb' : b ∈ B)
      (good : T (H+(u t-u a)) (C a b)) : U a t b ∨ V a t b := by
    have h₁ := ba t ht
    have h₂ := bb b hb'
    obtain ⟨hab,hbo,hn,hn'⟩ := old a ha b hb'
    have heq : D a b = 2^l*(3*b-2*a)+r := by unfold D u; ring
    obtain ⟨hbj,_,hne,_⟩ := he _ ht _ hb'
    have odd : OddBy (2^l) (u t-u b) := by
      refine ⟨(t-b)/2,?_⟩
      rw [show 2*((t-b)/2)+1 = t-b by omega]
      unfold u
      ring
    have hs : ¬ T (H+(u t-u b)) (D a b) := by
      rw [heq]
      exact slow _ _ (by omega) odd (by omega)
    exact hit hr (hd _ _ hab hbo hn hn') hn hn' (ba a ha) h₂ hs good
  suffices hh : 4*Q+2 ≤ 4*Q+1 by omega
  apply pressure hA hB U V hu hv
  intro a ha t ht b hbb hne
  have h₁ := ba a ha
  have h₂ := ba t ht
  have hs := s.opposed (sub_ne_zero.mpr (hi.ne hne.symm)) (by omega) (C a b)
  rw [show C a b-(u t-u a) = C t b by unfold C; omega,neg_sub] at hs
  by_cases h : T (H+(u t-u a)) (C a b)
  · exact (one _ ha _ ht _ hbb h).imp_right Or.inl
  · exact Or.inr (Or.inr (one _ ht _ ha _ hbb (not_not.mp (mt hs.mpr h))))

end Erdos195.Parallel
