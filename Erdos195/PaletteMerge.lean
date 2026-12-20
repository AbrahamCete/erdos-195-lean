import Erdos195.AlbumLimit
import Erdos195.EscapeNat

/-!
# Interleaving two clocks with arbitrary finite precedence requests

Here a permutation acts as a timestamp map: the input is a ray coordinate.
The common clock preserves both component orders exactly.
-/

namespace Erdos195.Palette

def ReverseSafe (p : ℕ → ℕ) : Prop :=
  ∀ a t : ℕ, 0 < t → p (a+2*t) < p (a+t) → p (a+t) < p a → False

def Agrees (p : ℕ → ℕ) (j : ℕ) (q : ℕ → ℕ) : Prop :=
  ∀ x y, p (2*x+j) < p (2*y+j) ↔ q x < q y

def Speed (p : ℕ → ℕ) (j : ℕ) (H : ℕ → ℕ) : Prop :=
  ∀ x y, x%2 = j → y%2 ≠ j → x ≤ H y → p x < p y

private theorem flatten (p : ℕ → ℕ) (hi : Function.Injective p) :
    ∃ r : ℕ ≃ ℕ, ∀ x y, r x < r y ↔ p x < p y := by
  let : Infinite (Set.range p) := (Set.infinite_range_of_injective hi).to_subtype
  let g := Nat.Subtype.orderIsoOfNat (Set.range p)
  let e := Equiv.ofInjective p hi
  refine ⟨e.trans g.symm.toEquiv,fun x y => ?_⟩
  change g.symm (e x) < g.symm (e y) ↔ p x < p y
  exact g.symm.lt_iff_lt

/-- The fast child `j` is placed by the first clock, the other child
by the second. There is no monotonicity condition on `H`. -/
theorem merge (p q : ℕ ≃ ℕ) {j : ℕ} (hj : j ≤ 1) (H : ℕ → ℕ) :
    ∃ r : ℕ ≃ ℕ, Agrees r j p ∧ Agrees r (1-j) q ∧ Speed r j H := by
  let cost := fun t => (Finset.range (H (2*q.symm t+(1-j))+1)).sup p
  let fee := fun n => (Finset.range (n+1)).sup cost
  let slow := fun n => 2*(n+fee n)+1
  have hm : StrictMono slow := by
    intro a b hab
    have hh : fee a ≤ fee b := Finset.sup_le fun t ht =>
      Finset.le_sup (f := cost) ((Finset.range_mono (Nat.succ_le_succ hab.le)) ht)
    unfold slow
    omega
  let key (x : ℕ) := if x%2 = j then 2*p (x/2) else slow (q (x/2))
  have hi : Function.Injective key := by
    intro x y he
    unfold key at he
    split at he <;> split at he
    · have := p.injective (show p (x/2) = p (y/2) by omega)
      omega
    · unfold slow at he; omega
    · unfold slow at he; omega
    · have := q.injective (hm.injective he)
      omega
  obtain ⟨r,hr⟩ := flatten key hi
  refine ⟨r,fun x y => ?_,fun x y => ?_,fun x y hx hy he => ?_⟩
  · rw [hr]
    simp only [key,ite_eq_left (show (2*x+j)%2 = j by omega),
      ite_eq_left (show (2*y+j)%2 = j by omega),show (2*x+j)/2 = x by omega,
      show (2*y+j)/2 = y by omega]
    omega
  · rw [hr]
    simp only [key,ite_eq_right (show (2*x+(1-j))%2 ≠ j by omega),
      ite_eq_right (show (2*y+(1-j))%2 ≠ j by omega),show (2*x+(1-j))/2 = x by omega,
      show (2*y+(1-j))/2 = y by omega]
    exact hm.lt_iff_lt
  rw [hr]
  have hw : p (x/2) ≤ cost (q (y/2)) := by
    apply Finset.le_sup (f := p)
    rw [Finset.mem_range,q.symm_apply_apply,show 2*(y/2)+(1-j) = y by omega]
    omega
  have hv : cost (q (y/2)) ≤ fee (q (y/2)) :=
    Finset.le_sup (f := cost) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  simp only [key,ite_eq_left hx,ite_eq_right hy,slow]
  omega

end Erdos195.Palette
