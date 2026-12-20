import Erdos195.InwardReflect

/-!
# Doubling the excess over a low net

Every reflection doubles the excess H - T. Moving down a child costs
one bit of resolution but does not rescale any physical measurement.
-/

namespace Erdos195.Inward.View

variable {K : ℕ} {v : View K} {n k : ℕ} {T H U j b : ℤ}

def Returns (v : View K) (n : ℕ) (T j b : ℤ) := ∀ a, v.p a < n →
  v.V ≤ v.u a ∧ v.u a ≤ T → a%2 = j → v.p (2*b-a) < n

theorem images_at {t : ℕ} (h : v.Low t T (k+1)) (hj : 0 ≤ j ∧ j < 2)
    (hb : H ≤ v.u b) (hr : ∀ a, v.p a < t → v.V ≤ v.u a ∧ v.u a ≤ T →
      a%2 = j → v.p (2*b-a) < n) :
    (v.down j).High n (2*H-T) k := by
  intro r
  obtain ⟨a,ha,hu,i,he⟩ := h (2*b-(2*r+j))
  have hh : a = 2*b-(2*r+j)+2*(2^k*i) := by rw [he,pow_succ]; ring
  have ht := hr a ha hu (by omega)
  let x := r+2^k*(-i)
  have he' : 2*x+j = 2*b-a := by unfold x; rw [mul_neg]; omega
  refine ⟨x,?_,?_, -i,rfl⟩
  · change v.p (2*x+j) < n
    rwa [he']
  · change 2*H-T ≤ v.u (2*x+j)
    rw [he',v.third]
    omega

theorem images (h : v.Low n T (k+1)) (hj : 0 ≤ j ∧ j < 2)
    (hb : H ≤ v.u b) (hr : v.Returns n T j b) :
    (v.down j).High n (2*H-T) k := images_at h hj hb hr

variable {v : View 0}

theorem return_slow (h : v.Low n T k) (hk : 3 ≤ k) (hf : v.Floor n T)
    (hj : v.Phase j) (hb : v.p b < n) (he : b%2 ≠ j) (hu : cost*T ≤ v.u b) :
    v.Returns n T j b := fun _ ha hu' hp =>
  (transfer (Net.weaken h hk) hf hj ha hu' hp he hu).trans hb

theorem amplify (h : v.Low n T (k+1)) (hh : v.High n H (k+1))
    (hk : 3 ≤ k+1) (hf : v.Floor n T) (hj : v.Phase j) (hu : cost*T ≤ H) :
    (v.down j).High n (2*H-T) k := by
  have := hj.bit
  obtain ⟨c,hc,hm,he⟩ := Net.pick hh (by omega) (show 0 ≤ 1-j ∧ 1-j < 2 by omega)
  exact images h hj.bit hm (return_slow h hk hf hj hc (by omega) (hu.trans hm))

theorem compound (s : ℕ) (h : v.Low n T (s+3)) (hh : v.High n H (s+3))
    (hf : v.Floor n T) (hu : cost*T ≤ H) :
    ∃ b, v.p b < n ∧ T + 2^s*(H-T) ≤ v.u b := by
  induction s generalizing v H with
  | zero =>
    obtain ⟨b,hb,hm,_⟩ := hh 0
    exact ⟨b,hb,by norm_num; omega⟩
  | succ s ih =>
    have h' : v.Low n T (s+3+1) := h
    obtain ⟨j,hj⟩ := v.phase_exists
    have hh' := amplify h' hh (by omega) hf hj hu
    have hm : cost*T ≤ 2*H-T := by
      have := Low.scale h' (by omega)
      have := v.pos
      unfold cost at *
      omega
    obtain ⟨b,hb,he⟩ := ih (Low.child h' j) hh' (hf.down _) hm
    refine ⟨2*b+j,hb,?_⟩
    rw [show T+2^(s+1)*(H-T) = T+2^s*(2*H-T-T) by ring]
    exact he

end Erdos195.Inward.View
