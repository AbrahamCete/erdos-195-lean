import Erdos195.BeaconOpposed

/-!
# Cofinite orientation at one split

A wrong-way middle triple would require inversions at both outer edges.
The first phase localizes the centre near zero. The two inner points
then occupy opposite slots of the same child. Its *opposite* phases
put at least one of the two outer edges in the correct order.
-/

namespace Erdos195.Beacon
open Chord

variable {p : Ranking} {x y j k b d : ℤ} {K : ℕ}

def Oriented (p : Ranking) (j B : ℤ) := ∀ b d, 0 < d → d%2=1 →
  (B ≤ d ∨ B ≤ b ∨ b ≤ -B) → p (b-d) < p b → p b < p (b+d) → b%2 = j

theorem Compass.outer (h : Compass p) (h₁ : p (b-d) < p b) (h₂ : p b < p (b+d)) :
    ¬p (b+d) < p (b+2*d) ∧ ¬p (b-2*d) < p (b-d) := by
  constructor
  · have := h.free (b-d) b h₁
    rw [show 2*b-(b-d) = b+d by omega,show 3*b-2*(b-d) = b+2*d by omega] at this
    exact this h₂
  · intro ht
    have := h.free _ _ ht
    rw [show 2*(b-d)-(b-2*d)=b by omega,show 3*(b-d)-2*(b-2*d)=b+d by omega] at this
    exact this h₁ h₂

private theorem close_centre (h : Compass p) (f : Phase p j)
    (g : Phase (rev p) (1-j)) :
    ∃ B : ℤ, 1 ≤ B ∧ ∀ b d, 0 < d → d%2=1 → b%2 ≠ j →
      p (b-d) < p b → p b < p (b+d) → (b < B ∨ 2*b < d) ∧ (-b < B ∨ -2*b < d) := by
  obtain ⟨A,_,ha⟩ := h.inner 2 (by decide)
  obtain ⟨C,_,hc⟩ := h.rev.inner 2 (by decide)
  obtain ⟨S,hs⟩ := f.eventual
  obtain ⟨T,ht⟩ := g.eventual
  have := f.bit
  refine ⟨max 1 (max (max A C) (max S T)),by omega,?_⟩
  intro b d hd ho hj h₁ h₂
  obtain ⟨left,right⟩ := Compass.outer h h₁ h₂
  constructor
  · by_contra! hbad
    apply left
    apply ha _ _ (by omega) (by omega) _ (by omega) ((hs _ (by omega)).mpr (by omega))
    rw [abs_eq_max_neg]
    omega
  · by_contra! hbad
    apply right
    rw [show b-2*d= -(2*d-b) by omega,show b-d= -(d-b) by omega]
    apply hc (2*d-b) (d-b) (by omega) (by omega) _ (by omega)
      ((ht _ (by omega)).mpr (by omega))
    rw [abs_eq_max_neg]
    omega

private theorem child_test (h : Compass p) (j : ℤ) :
    ∃ T : ℤ, ∀ b d, T ≤ b+d → T ≤ d-b → d%2=1 → (b+d)%2=j →
      Fast p 2 (b+d) ∨ ¬Fast (rev p) 2 (d-b) := by
  obtain ⟨u,hu⟩ := (h.down j).phase
  obtain ⟨v,hv⟩ := (h.down j).rev.phase
  have ne : u ≠ v := fun e => (h.down j).opposed hu (e.symm ▸ hv)
  have he : rev (child p j) = child (rev p) (-j) := by
    funext a
    unfold rev child
    congr 1
    omega
  rw [he] at hv
  obtain ⟨A,ha⟩ := hu.second
  obtain ⟨B,hb⟩ := hv.second
  have := hu.bit
  have := hv.bit
  refine ⟨max A B,fun b d hx hy ho hj => ?_⟩
  rw [ha _ (by omega) (by omega),hb _ (by omega) (by omega)]
  omega

theorem Compass.oriented (h : Compass p) (f : Phase p j) :
    ∃ B : ℤ, 1 ≤ B ∧ Oriented p j B := by
  obtain ⟨u,hu⟩ := h.rev.phase
  have ne : j ≠ u := fun e => h.opposed f (e.symm ▸ hu)
  have := f.bit
  have := hu.bit
  rw [show u=1-j by omega] at hu
  obtain ⟨A,hA,ha⟩ := close_centre h f hu
  obtain ⟨C,hc⟩ := child_test h j
  obtain ⟨D,_,hd⟩ := h.long 3 (by decide)
  obtain ⟨E,_,he⟩ := h.rev.long 3 (by decide)
  obtain ⟨P,hp⟩ := f.eventual
  obtain ⟨Q,hq⟩ := hu.eventual
  let B := max (max A C) (max (max D E) (max P Q))
  have hb : A ≤ B ∧ C ≤ B ∧ D ≤ B ∧ E ≤ B ∧ P ≤ B ∧ Q ≤ B := by
    refine ⟨(le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  unfold B at hb
  generalize max (max A C) (max (max D E) (max P Q)) = W at hb
  refine ⟨4*W,by omega,?_⟩
  intro b d pos ho big h₁ h₂
  by_contra hn
  obtain ⟨c₁,c₂⟩ := ha _ _ pos ho hn h₁ h₂
  obtain ⟨left,right⟩ := Compass.outer h h₁ h₂
  have low : 2*W ≤ d ∧ -d ≤ 2*b ∧ 2*b ≤ d := by omega
  rcases hc b d (by omega) (by omega) ho (by omega) with fh|fh
  · apply left
    apply hd (b+d) (b+2*d) (by omega) (by omega) _ (by omega)
      ((hp _ (by omega)).mpr (by omega)) (.inl fh)
    rw [abs_eq_max_neg]
    omega
  · apply right
    rw [show b-2*d= -(2*d-b) by omega,show b-d= -(d-b) by omega]
    apply he (2*d-b) (d-b) (by omega) (by omega) _ (by omega)
      ((hq _ (by omega)).mpr (by omega)) (.inr fh)
    rw [abs_eq_max_neg]
    omega

theorem outer (h : Budget p K) (h₁ : p (b-d) < p b) (h₂ : p b < p (b+d)) :
    ¬p (b+d) < p (b+2*d) ∧ ¬p (b-2*d) < p (b-d) :=
  Compass.outer h.compass h₁ h₂

theorem Budget.oriented (h : Budget p K) (f : Phase p j) :
    ∃ B : ℤ, 1 ≤ B ∧ Oriented p j B :=
  Compass.oriented h.compass f

end Erdos195.Beacon
