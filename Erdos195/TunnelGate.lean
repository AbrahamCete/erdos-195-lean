import Erdos195.Tunnel

/-!
# Constant-cost distant comparisons with arbitrary same-child witness

The price is independent of the distance being crossed. In physical
coordinates it grows linearly with the distance to the witness.
-/

namespace Erdos195.Direction.Tunnel

variable {R : RelationZ} {L H x y z g : ℤ}

/-- Two consecutive starts supply an outgoing edge. Four consecutive
endpoints supply an incoming edge a double step away in either parity. -/
private theorem ends (w : Window R 0 y) (hy : 5 ≤ y) :
    ∃ i j : ℤ, 0 ≤ i ∧ i ≤ 1 ∧ y-3 ≤ j ∧ j ≤ y ∧
      (j-i)%2 = 1 ∧ R i (i+1) ∧ R (j-2) j := by
  have hx : ∃ i : ℤ, 0 ≤ i ∧ i ≤ 1 ∧ R i (i+1) := by
    rcases w.either (a := 0) (by omega) (by decide : (0:ℤ) < 1)
      (by omega) with h|h
    · exact ⟨0,by omega,by omega,h⟩
    exact ⟨1,by omega,by omega,h⟩
  obtain ⟨i,hi,hu,hr⟩ := hx
  let z := y-(y-i-1)%2
  have h₀ : y-1 ≤ z ∧ z ≤ y ∧ (z-i)%2 = 1 := by unfold z; omega
  rcases w.either (a := z-4) (by omega) (by decide : (0:ℤ) < 2)
      (by omega) with h|h
  · exact ⟨i,z-2,hi,hu,by omega,by omega,by omega,hr,by
      rwa [show z-2-2 = z-4 by omega,show z-2 = z-4+2 by omega]⟩
  exact ⟨i,z,hi,hu,by omega,by omega,h₀.2.2,hr,by
    rwa [show z-4+2 = z-2 by omega,show z-4+2*2 = z by omega] at h⟩

private theorem route (w : Window R L H) (hg : 0 < g) (ho : 16*g < y-x)
    (hl : L ≤ x) (hu : y ≤ H) :
    ∃ a b n k : ℤ, x < a ∧ a ≤ x+4*g ∧ 0 < k ∧ k ≤ 7 ∧ k%2 = 1 ∧
      b = y-g*k ∧ 0 < n ∧ n%2 = 1 ∧ b = a+2*g*n ∧ R a (a+2*g) ∧ R (b-2*(2*g)) b := by
  let r := x+1+(y-g-x-1)%(2*g)
  let m := (y-g-x-1)/(2*g)
  have hq : 0 < 2*g := by omega
  have hr : x < r ∧ r ≤ x+2*g := by
    have := Int.emod_nonneg (y-g-x-1) hq.ne'
    have := Int.emod_lt_of_pos (y-g-x-1) hq
    unfold r; omega
  have he : r+2*g*m = y-g := by
    have := Int.emod_add_mul_ediv (y-g-x-1) (2*g)
    unfold r m; omega
  have hm : 5 ≤ m := (Int.le_ediv_iff_mul_le hq).mpr (by omega)
  have hw := w.affine r hq (A := 0) (B := m) (by omega) (by omega)
  obtain ⟨i,j,hi,hu',hj,hj',hp,hs,ht⟩ := ends hw hm
  let a := r+2*g*i
  let b := r+2*g*j
  have hl' : 0 ≤ 2*g*i := mul_nonneg hq.le hi
  have hh := mul_le_mul_of_nonneg_left hu' hq.le
  refine ⟨a,b,j-i,1+2*(m-j),by unfold a; omega,by unfold a; omega,by omega,
    by omega,by omega,?_,by omega,hp,?_,?_,?_⟩
  · rw [show y-g*(1+2*(m-j)) = y-g-2*g*m+2*g*j by ring]
    unfold b; omega
  · unfold a b; ring
  · unfold a; rwa [show r+2*g*i+2*g = r+2*g*(i+1) by ring]
  · unfold b; rwa [show r+2*g*j-2*(2*g) = r+2*g*(j-2) by ring]

/-- Endpoints of opposite parity with one outgoing unit comparison
and one incoming even comparison, at cost O(g), not O(y-x). -/
theorem arriving (w : Window R L H) (hxy : x < y) (hp : x%2 ≠ y%2)
    (hg : 0 < g) (he : g%2 = 0)
    (hl : L ≤ x-4*g*pad) (hu : y+4*g*pad ≤ H)
    (hi : R x (x+1)) (hj : R (y-g) y) : R x y := by
  have hh : 112000000000*g ≤ 4*g*pad := by unfold pad; omega
  obtain ⟨S,hs,hm⟩ := w.continue_right (show 0 < 4*g by omega)
    (show L ≤ x-56000*(4*g) by omega) hxy.le (by omega)
  have hs₀ : S x (x+1) := (hm _ _ hxy.le (by omega)).mp hi
  have hs₁ : S (y-g) y := (hm _ _ (by omega) le_rfl).mp hj
  by_cases short : y-x ≤ 16*g
  · exact (hm _ _ hxy.le le_rfl).mpr (hs.right_one le_rfl hxy (by omega) hp hs₀)
  obtain ⟨a,b,n,k,ha,h₁,hk,hk',hp',hb,hn,ho,eq,hi',hj'⟩ :=
    route w (x := x) (y := y) hg (by omega) (by omega) (by omega)
  have hk₁ := mul_pos hg hk
  have hk₂ := mul_le_mul_of_nonneg_left hk' hg.le
  have h₀ : a < b := by have := mul_pos (show 0 < 2*g by omega) hn; omega
  have h₂ : b < y := by omega
  have hm' : x%2 ≠ a%2 := by
    have h₃ : (g*k)%2 = 0 := by rw [Int.mul_emod,he]; simp
    rw [show 2*g*n = 2*(g*n) by ring] at eq
    omega
  have h₃ := (hm _ _ hxy.le (show a ≤ y by omega)).mpr
    (hs.right_one le_rfl ha (by omega) hm' hs₀)
  have h₄ := (hm b y h₂.le le_rfl).mpr (by
    rw [hb]
    exact hs.left hxy.le hg (by omega) hs₁ hk hp' (by omega))
  apply w.trans h₃ (w.trans _ h₄)
  exact mesh w (by omega : 0 < 2*g)
    (by rw [show 4*g*pad = 2*(2*g*pad) by ring] at hh hl; omega)
    (by rw [show 2*(2*g)*pad = 4*g*pad by ring]; omega) hn ho eq hi' hj'

end Erdos195.Direction.Tunnel
