import Erdos195.BillowCenter
import Erdos195.OutwardNat

/-!
# The reciprocal of the best simultaneous price is not summable

Define the price using only the actual packs and sublattice services
of the given ray. A clock extension and a time cut are used to prove
the estimate, but neither appears in the statistic.
-/

namespace Erdos195.Billow

open Outward

variable {w w' : ℕ → ℕ} {X z B : ℕ}

/-- Only inward temporal quadruples are forbidden. -/
def AgainstRay (w : ℕ → ℕ) :=
  ∀ a t : ℕ, 0 < t → w (a+3*t) < w (a+2*t) → w (a+2*t) < w (a+t) →
    w (a+t) < w a → False

theorem Center.mono (c : Center w X z B)
    (h : ∀ i j, w i < w j → w' i < w' j) : Center w' X z B := by
  refine ⟨c.lower,c.upper,?_⟩
  intro j hj hs
  obtain ⟨L,H,e,f,pos,s⟩ := c.run j hj hs
  refine ⟨L,H,e,f,pos,?_⟩
  intro u hu hu'
  obtain ⟨d,hd,r⟩ := s u hu hu'
  refine ⟨d,hd,?_⟩
  intro E he
  obtain ⟨S,v,large⟩ := r E he
  refine ⟨S,⟨v.steps,?_,v.clear,v.separate⟩,large⟩
  intro t ht
  obtain ⟨a,b,c',g⟩ := v.fires _ ht
  exact ⟨a,h _ _ b,h _ _ c',g⟩

private theorem available (w : ℕ → ℕ) (k : ℕ) :
    ∃ b : ℕ, ∃ z, Center w (2^k) z (2^b) := by
  refine ⟨k,2*2^k,le_rfl,by have := Nat.two_pow_pos k; omega,?_⟩
  intro j _ hs
  have b := Nat.mul_le_mul_right (2^k) (show 2 ≤ 64*(2^j)^2 by
    have := Nat.two_pow_pos j
    nlinarith)
  have := Nat.two_pow_pos k
  omega

open scoped Classical in
noncomputable def index (w : ℕ → ℕ) (k : ℕ) := Nat.find (available w k)

/-- Dyadic reciprocal of the smallest price for a simultaneous center. -/
noncomputable def flux (w : ℕ → ℕ) (k : ℕ) : ℝ := 1 / 2^(index w k)

open scoped Classical in
theorem center (w : ℕ → ℕ) (k : ℕ) : ∃ z, Center w (2^k) z (2^(index w k)) :=
  Nat.find_spec (available w k)

theorem flux_pos (w : ℕ → ℕ) (k : ℕ) : 0 < flux w k := by unfold flux; positivity

theorem price {p : Ranking} (hp : Function.Injective p) (against : Against p)
    (order : ∀ i j : ℕ, p i < p j → w i < w j) (J : ℕ) :
    Price p J (fun k => 2 * flux w k) := by
  classical
  intro k _ T
  dsimp only [flux]
  cases e : index w k with
  | zero =>
    have g : 0 ≤ density p T (2*2^k) := by unfold density; positivity
    norm_num
    linarith only [g,density_le p T (show 0 < 2^k by positivity)]
  | succ b =>
    rw [pow_succ (2:ℝ) b, show (2:ℝ) * (1 / (2^b*2)) = 1 / (↑(2^b:ℕ) : ℝ) by
      push_cast; field_simp]
    by_contra! h
    obtain ⟨z,d⟩ := dip (by positivity) h
    have fe : ∃ v, Center w (2^k) v (2^b) := ⟨z,(d.center hp against).mono order⟩
    have l : index w k ≤ b := Nat.find_min' (available w k) fe
    omega

/-- A divergent series intrinsic to the single, one-sided clock. -/
theorem divergent (hw : Function.Injective w) (h : AgainstRay w) :
    ¬ Summable (flux w) := by
  obtain ⟨p,hp,a,e⟩ := extend hw h
  have order (i j : ℕ) (g : p i < p j) : w i < w j := by rw [e,e] at g; omega
  intro sum
  exact Price.divergent hp (fun i => (mul_pos (by norm_num : (0:ℝ) < 2) (flux_pos w i)).le) (price hp a order 0) (sum.mul_left 2)

end Erdos195.Billow
