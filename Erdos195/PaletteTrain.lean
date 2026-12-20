import Erdos195.PaletteTube
import Erdos195.FiniteColours

/-!
# Parallel inversions at the two-thirds threshold
-/

namespace Erdos195.Palette

def Train (p : Ranking) (m u v : ℤ) (n k D : ℕ) : Prop :=
  ∃ x y d : ℤ, m ∣ x-u ∧ m ∣ y-v ∧ 0 < d.natAbs ∧ d.natAbs ≤ D ∧
    ∀ i : ℕ, i < k → Stretch p n (x+m*d*i) (y+2*m*d*i)

variable {p : Ranking} {m r h s a b y : ℤ} {i : ℕ}

private theorem first (hs : m ∣ s-r) (ha : m ∣ a-(r-2*h)) (i : ℕ) :
    m ∣ (2*s-(a+m*i))-(r+2*h) ∧ m ∣ (2*(2*s-(a+m*i))-s)-(r+4*h) := by
  obtain ⟨j,hj⟩ := hs
  obtain ⟨k,hk⟩ := ha
  refine ⟨⟨2*j-k-i,?_⟩,⟨3*j-2*k-2*i,?_⟩⟩
  · rw [mul_sub m,mul_sub m,mul_left_comm m 2 j]; omega
  rw [mul_sub m,mul_sub m,mul_left_comm m 3 j,mul_left_comm m 2 k,mul_left_comm m 2 (i:ℤ)]
  omega

private theorem second (hs : m ∣ s-r) (ha : m ∣ a-(r-2*h))
    (hy : m ∣ y-(r+h)) (i : ℕ) :
    m ∣ (2*y-(2*s-(a+m*i)))-r ∧ m ∣ (2*(2*y-(2*s-(a+m*i)))-y)-(r-h) := by
  obtain ⟨j,hj⟩ := hy
  obtain ⟨k,hk⟩ := (first hs ha i).1
  refine ⟨⟨2*j-k,?_⟩,⟨3*j-2*k,?_⟩⟩
  · rw [mul_sub m,mul_left_comm m 2 j]; omega
  rw [mul_sub m,mul_left_comm m 3 j,mul_left_comm m 2 k]
  omega

/-- The gap bound depends only on the requested length. Both the
modulus and the additive margin can be chosen afterwards. -/
theorem trains (hi : Function.Injective p) (h4 : FourFree p) (k : ℕ) :
    ∃ D : ℕ, ∀ (m r h : ℤ), 0 < m → ∀ n : ℕ,
      Train p m (r+2*h) (r+4*h) n k D ∨ Train p m r (r-h) n k D := by
  classical
  obtain ⟨W,hW⟩ := Barrage.colour_interval k Bool
  refine ⟨W,fun m r h hm n => ?_⟩
  obtain ⟨T,ht⟩ := tube hi h4 hm r h n W
  obtain ⟨R,hR⟩ := radius hi T
  obtain ⟨y,hy,_,hy'⟩ := ahead hm (r+h) R
  obtain ⟨s,a,hs,ha,he⟩ := ht y (hR y (by omega)) hy'
  let c (i : ℕ) := 2*s-(a+m*i)
  let z (i : ℕ) := 2*y-c i
  let A (i : ℕ) := Stretch p n (c i) (2*c i-s)
  obtain ⟨b,d,u,hd,hD,hg⟩ := hW (fun i => decide (A i))
  cases u
  · right
    have hc := second hs ha hy' b
    refine ⟨z b,2*z b-y,(d:ℤ),hc.1,hc.2,by omega,by omega,fun i hi' => ?_⟩
    obtain ⟨hl,hh⟩ := hg i hi'
    have hw : ¬ A (b+d*i) := of_decide_eq_false hh
    have hz : Stretch p n (z (b+d*i)) (2*z (b+d*i)-y) := (he _ hl).resolve_left hw
    rw [show z b+m*d*i = z (b+d*i) by unfold z c; push_cast; ring,
      show 2*z b-y+2*m*d*i = 2*z (b+d*i)-y by unfold z c; push_cast; ring]
    exact hz
  left
  have hc := first hs ha b
  refine ⟨c b,2*c b-s,-(d:ℤ),hc.1,hc.2,by omega,by omega,fun i hi' => ?_⟩
  obtain ⟨_,hh⟩ := hg i hi'
  rw [show c b+m*(-(d:ℤ))*i = c (b+d*i) by unfold c; push_cast; ring,
    show 2*c b-s+2*m*(-(d:ℤ))*i = 2*c (b+d*i)-s by unfold c; push_cast; ring]
  exact of_decide_eq_true hh

end Erdos195.Palette
