import Erdos195.InwardBoost

/-!
# The two eventual preferences are opposite

A common preferred bit would reflect negative predecessors into
positive ones at every large slow centre and reflect far positive
predecessors back. Choose the centre modulo four so that the preferred
residue of one quarter is sent to the slow residue of the other.
Amplification then strictly increases a maximum before the same time.
-/

namespace Erdos195.Inward.View

variable {v : View 0} {j T t x y δ : ℤ}

private theorem first_echo (h : v.Light T j) (hj : 0 ≤ j ∧ j < 2)
    (ht : t%2 = j) (hy : y%2 ≠ j) (he : 2*y+t = 4*δ+j)
    (hu : max T 1 ≤ v.u y) (hx : 0 < (v.flip.quarter t).u x)
    (hp : (v.flip.quarter t).p x < v.p y) :
    (v.quarter j).p (x+δ) < v.p y ∧
    (v.quarter j).u (x+δ) = 2*v.u y + (v.flip.quarter t).u x := by
  simp only [quarter_u,quarter_p,flip_u,flip_p] at hx hp ⊢
  let a := -(4*x+t)
  have hc := v.third a y
  have he' : 4*(x+δ)+j = 2*y-a := by unfold a; omega
  rw [he']
  exact ⟨h.reflect (by unfold a; omega) hy (by unfold a at *; omega)
    (by unfold a at *; omega) (by unfold a at *; omega) hp,
    by unfold a at *; omega⟩

private theorem second_echo (h : v.flip.Light T j) (hj : 0 ≤ j ∧ j < 2)
    (hy : y%2 ≠ j) (he : 2*y+t = 4*δ+j)
    (hu : max T 1 ≤ v.u y) (hx : 3*v.u y < (v.quarter j).u x)
    (hp : (v.quarter j).p x < v.p y) :
    (v.flip.quarter t).p (x-δ) < v.p y ∧
    (v.flip.quarter t).u (x-δ) = (v.quarter j).u x - 2*v.u y := by
  simp only [quarter_u,quarter_p] at hx hp ⊢
  have he' : 4*(x-δ)+t = 2*(-y)- -(4*x+j) := by omega
  rw [he']
  have hu' : v.flip.u (-y) = -v.u y := by simp
  have hx' : v.flip.u (-(4*x+j)) = -v.u (4*x+j) := by simp
  have hp' : v.flip.p (-(4*x+j)) < v.flip.p (-y) := by simpa
  have hc := v.flip.third (-(4*x+j)) (-y)
  have hl := h.reflect (a := -(4*x+j)) (b := -y)
    (by omega) (by omega) (by omega) (by omega) (by omega) hp'
  exact ⟨by simpa only [flip_p,neg_neg] using hl,by omega⟩

set_option maxHeartbeats 600000 in
theorem Phase.opposed (h : v.Phase j) (hn : v.flip.Phase j) : False := by
  have hj := h.bit
  let s := 1-j
  let t := j-2*s
  let U := v.flip.quarter t
  let W := v.quarter j
  obtain ⟨T,ht⟩ := h.light
  obtain ⟨N,hN⟩ := hn.light
  obtain ⟨k,hk⟩ := W.phase_exists
  obtain ⟨l,hl⟩ := U.phase_exists
  obtain ⟨A,hA⟩ := hk.boost
  obtain ⟨B,hB⟩ := hl.boost
  obtain ⟨z,hz,_⟩ := U.unbounded 0 1 (max 1 B) (by decide)
  obtain ⟨y,hp,hy,i,he⟩ := v.affine_choice (U.p z+1) (max (max T N) (max A 1))
    (s+2*(1+k-l)) 4 (by decide)
  let δ := 1+k-l+2*i
  have h₀ : t%2 = j := by unfold t s; omega
  have h₁ : y%2 ≠ j := by unfold s at he; omega
  have h₂ : 2*y+t = 4*δ+j := by unfold t δ; omega
  obtain ⟨b,hb,_,hmax⟩ := U.peak (v.p y) (fun _ => True) ⟨z,by omega,trivial⟩
  have hu := hmax z (by omega) trivial
  have h₃ : b%2 = l := by
    by_contra he'
    obtain ⟨c,_,hc,hc'⟩ := hB b (by omega) he'
    have := hmax c (hc.trans hb) trivial
    omega
  obtain ⟨hc,hc'⟩ := first_echo ht hj h₀ h₁ h₂ (by omega)
    (show 0 < U.u b by omega) hb
  change W.p (b+δ) < v.p y at hc
  change W.u (b+δ) = 2*v.u y + U.u b at hc'
  obtain ⟨w,_,hw,hw'⟩ := hA (b+δ) (by omega)
    (by unfold δ; have := hk.bit; have := hl.bit; omega)
  obtain ⟨hr,hr'⟩ := second_echo hN hj h₁ h₂ (by omega)
    (show 3*v.u y < W.u w by omega) (hw.trans hc)
  change U.p (w-δ) < v.p y at hr
  change U.u (w-δ) = W.u w - 2*v.u y at hr'
  have := hmax _ hr trivial
  omega

end Erdos195.Inward.View
