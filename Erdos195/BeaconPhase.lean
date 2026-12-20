import Erdos195.BeaconBridge

/-!
# The phase at infinity and an unconditional interior comparison

No relative gap is lost in going to a finer fixed mesh. In particular
if the two reflected endpoints are still well inside the ray, no
condition on the second sign is needed.
-/

namespace Erdos195.Beacon
open Chord

variable {p : Ranking} {x y j D : ℤ} {K : ℕ}

def rev (p : Ranking) : Ranking := fun x => p (-x)

theorem rev_inj (hp : Function.Injective p) : Function.Injective (rev p) :=
  fun _ _ e => neg_injective (hp e)

theorem Few.rev (h : Few K p) (hp : Function.Injective p) : Few K (Beacon.rev p) := by
  obtain ⟨E,he,h⟩ := h
  refine ⟨E.image (fun t => -t-2),Finset.card_image_le.trans he,?_⟩
  intro t ht
  refine Finset.mem_image.mpr ⟨-t-2,h _ ?_,by omega⟩
  unfold Turn Fast at ht ⊢
  unfold Beacon.rev at ht
  rw [show -(t+1) = -t-2+1 by omega,show -(t+1+1) = -t-2 by omega] at ht
  rw [show -t-2+1+1 = -t by omega]
  have := hp.ne (by omega : -t-2 ≠ -t-2+1)
  have := hp.ne (by omega : -t-2+1 ≠ -t)
  omega

theorem Budget.rev (h : Budget p K) : Budget (Beacon.rev p) K := by
  refine ⟨rev_inj h.inj,?_,?_⟩
  · intro a b hab
    have hc := h.free (-a) (-b) hab
    rw [show 2*(-b)- -a = -(2*b-a) by omega,show 3*(-b)-2*(-a) = -(3*b-2*a) by omega] at hc
    exact hc
  · intro k r
    rw [show zoom (Beacon.rev p) k r = Beacon.rev (zoom p k (-r)) by
      funext a; unfold zoom Beacon.rev; congr 1; ring]
    exact (h.few k (-r)).rev (zoom_inj h.inj _ _)

structure Phase (p : Ranking) (j : ℤ) : Prop where
  bit : 0 ≤ j ∧ j < 2
  eventual : ∃ T : ℤ, ∀ x, T ≤ x → (Fast p 1 x ↔ x%2 = j)

theorem Budget.phase (h : Budget p K) : ∃ j, Phase p j := by
  obtain ⟨T,ht⟩ := h.unit (b := 64*(4*(K:ℤ)+1)) le_rfl
  by_cases hf : Fast p 1 T
  · refine ⟨T%2,⟨by omega,by omega⟩,T,?_⟩
    intro x hx
    rw [ht.phase T x (x-T) le_rfl hx (by ring)]
    unfold Fast at hf ⊢
    split <;> omega
  · refine ⟨1-T%2,⟨by omega,by omega⟩,T,?_⟩
    intro x hx
    rw [ht.phase T x (x-T) le_rfl hx (by ring)]
    unfold Fast at hf ⊢
    split <;> omega

theorem Phase.second (h : Phase (child p x) j) :
    ∃ B : ℤ, ∀ z, B ≤ z → (z-x)%2=0 →
      (Fast p 2 z ↔ z%4=(2*j+x)%4) := by
  obtain ⟨T,ht⟩ := h.eventual
  refine ⟨2*T+x,fun z hz he => ?_⟩
  have hc := ht ((z-x)/2) (by omega)
  unfold Fast child at hc
  rw [show 2*((z-x)/2)+x=z by omega,show 2*((z-x)/2+1)+x=z+2 by omega] at hc
  rw [Fast,hc]
  have := h.bit
  omega

theorem Budget.inner (h : Budget p K) (D : ℤ) (hd : 1 ≤ D) :
    ∃ B : ℤ, 1 ≤ B ∧ ∀ x y, B ≤ 2*x-y → B ≤ 2*y-x →
      |y-x| ≤ D*min (2*x-y) (2*y-x) → (y-x)%2 = 1 → Fast p 1 x → p x < p y := by
  obtain ⟨T,ht⟩ := h.flat
  obtain ⟨R,hr,hu⟩ := h.long D hd
  refine ⟨max T R,by omega,?_⟩
  intro x y he he' hsz ho hf
  let L := min (2*x-y) (2*y-x)
  let U := max (2*x-y) (2*y-x)
  have low : T ≤ L := by unfold L; omega
  have bx : Band L U x := by unfold L U Band; omega
  have by' : Band L U y := by unfold L U Band; omega
  have ba : Band L U (2*x-y) := ⟨min_le_left _ _,le_max_left _ _⟩
  have bb : Band L U (2*y-x) := ⟨min_le_right _ _,le_max_right _ _⟩
  have check (a b : ℤ) (ia : Band L U a) (ib : Band L U b) (e : |b-a|=|y-x|)
      (o : (b-a)%2=1) : Link p a b := by
    have ha := ia.1
    have hb := ib.1
    have hr' : R ≤ L := by unfold L; omega
    exact hu a b (by omega) (by omega) (e.le.trans (hsz.trans
      (mul_le_mul_of_nonneg_left (le_min ha hb) (by omega)))) o
  apply reflect h.inj h.free (ht L U low) bx by' ba bb ho hf (check x y bx by' rfl ho)
  · apply check x _ bx ba _ (by omega)
    rw [show 2*x-y-x= -(y-x) by omega,abs_neg]
  · apply check _ y bb by' _ (by omega)
    rw [show y-(2*y-x)= -(y-x) by omega,abs_neg]

end Erdos195.Beacon
