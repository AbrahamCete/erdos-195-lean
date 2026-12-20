import Erdos195.TunnelBoost

/-!
# An arbitrary odd link for constant padding

Launch from both ends of a long link. The launch from the right is on
the dual order at mesh two. Their incoming and outgoing edges therefore
have exactly the right ratio for a new instance at mesh four. The cost
of the next padding is paid for by the distance already traversed.
-/

namespace Erdos195.Direction.Tunnel

variable {R : RelationZ} {L H x y : ℤ}

private theorem reverse_two (w : Window R L H) (hl : L ≤ -pad) (hr : y+2*pad ≤ H)
    (hy : 1000*pad < y) (hj : R (y-2) y) {z : ℤ} (hz : z%2 = 1) :
    ∃ i : ℤ, 4*pad ≤ i ∧ i ≤ 5*pad ∧ i%4 = z%4 ∧
      R (y-2*i) y ∧ R (y-2*i-8) (y-2*i) := by
  have hh := large
  have hw := w.dual.affine (-y) (by decide : (0:ℤ) < 2)
    (A := -pad) (B := 6*pad) (by omega) (by omega)
  obtain ⟨i,hi,hu,he,h₀,h₁⟩ := boost hw le_rfl le_rfl
    (by simpa only [show -(-y+2*1) = y-2 by omega,show -(-y+2*0) = y by omega] using hj) hz
  refine ⟨i,hi,hu,he,?_,?_⟩
  · simpa only [show -(-y+2*i) = y-2*i by omega,show -(-y+2*0) = y by omega] using h₀
  · simpa only [show -(-y+2*i) = y-2*i by omega,show -(-y+2*(i+4)) = y-2*i-8 by omega] using h₁

/-- At every distance, an outgoing unit edge at the left endpoint
and an incoming double edge at the right determine the odd comparison. -/
theorem crossing {R : RelationZ} {L H y : ℤ} (w : Window R L H)
    (hl : L ≤ -pad) (hr : y+2*pad ≤ H) (hy : 0 < y)
    (hp : y%2 = 1) (hi : R 0 1) (hj : R (y-2) y) : R 0 y := by
  have hh := large
  by_cases small : y ≤ 1000*pad
  · exact first w hl (by omega) hy small hp
      (by decide : (0:ℤ) < 2) (by decide) (by decide) hi hj
  obtain ⟨u,hu,hu',he,hs,hs'⟩ := boost w hl (by omega) hi
    (show (y-2)%2 = 1 by omega)
  obtain ⟨i,hv,hv',hf,ht,ht'⟩ := reverse_two w hl hr (by omega) hj
    (show ((y-u-4)/2)%2 = 1 by omega)
  let d := (y-2*i-u)/4
  have hd : 0 < d ∧ d < y ∧ d%2 = 1 ∧ y-2*i = u+4*d := by unfold d; omega
  have hw := w.affine u (by decide : (0:ℤ) < 4)
    (A := -pad) (B := d+2*pad) (by omega) (by omega)
  have hc := crossing hw le_rfl le_rfl hd.1 hd.2.2.1
    (by simpa using hs') (by
      rwa [show u+4*(d-2) = y-2*i-8 by omega,← hd.2.2.2])
  change R (u+4*0) (u+4*d) at hc
  rw [← hd.2.2.2,show u+4*0 = u by ring] at hc
  exact w.trans hs (w.trans hc ht)
termination_by y.toNat
decreasing_by omega

/-- The same result in physical coordinates on an arbitrary mesh. -/
theorem mesh (w : Window R L H) {q n : ℤ} (hq : 0 < q)
    (hl : L ≤ x-q*pad) (hu : y+2*q*pad ≤ H)
    (hn : 0 < n) (hp : n%2 = 1) (he : y = x+q*n)
    (hi : R x (x+q)) (hj : R (y-2*q) y) : R x y := by
  have hw := w.affine x hq (A := -pad) (B := n+2*pad)
    (by rw [mul_neg,← sub_eq_add_neg]; exact hl)
    (by rw [show x+q*(n+2*pad) = x+q*n+2*q*pad by ring,← he]; exact hu)
  have hh := crossing hw le_rfl le_rfl hn hp (by simpa using hi)
    (by rwa [show x+q*(n-2) = y-2*q by rw [he]; ring,← he])
  simpa only [mul_zero,add_zero,← he] using hh

end Erdos195.Direction.Tunnel
