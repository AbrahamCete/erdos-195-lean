import Erdos195.BranchGrid

/-! # The short-comparison budget on a priced grid -/

namespace Erdos195.Branch.Grid
open Flare

variable {M : Budget} {x : ℤ} {k n : ℕ} (v : Grid M k)

private theorem move (w : Run (lane v.p (v.u x) (2^k)) (-100) n) :
    Run v.q (x-100) n := by
  let R := Earlier v.q
  have he (z : ℤ) : lane v.p (v.u x) (2^k) (z-x) = v.q z := by
    unfold lane
    rw [←v.add, show x+(z-x) = z by omega]
    rfl
  have hr (a t : ℤ) :
      lane v.p (v.u x) (2^k) (a-x+t) = v.q (a+t) := by
    rw [show a-x+t=a+t-x by omega];exact he _
  have hi := v.inj
  have hl : Line R :=
    ⟨fun h => not_lt_of_gt h,fun h h' => lt_trans h h',
      fun h => lt_or_gt_of_ne (hi.ne h)⟩
  refine ⟨⟨hl,by positivity,fun a ha => ?_⟩,hi⟩
  have g := w.band.patch (a-x) (by omega)
  refine ⟨hl,?_,?_⟩
  · intro b t hb ht hu
    have := g.falling (b-x) t (by omega) ht (by omega)
    simp only [Earlier,he,hr] at this
    exact this
  · intro b t hb ht hu
    have := g.rising (b-x) t (by omega) ht (by omega)
    simp only [Earlier,he,hr] at this
    exact this

private theorem clear (h : Deny v.p M) (hx : fee M k ≤ v.u x)
    {m : ℤ} (hm : 2^k*m ≤ 8*v.u x) : Clear v.p (v.u x) (2^k) (toll (2^k) m) := by
  intro i t hi ht hc hh
  have hh' : 0 < v.u x+2^k*i := by
    have := v.enough;have := step (k := k);omega
  apply h k (v.u x+2^k*i) (2^k*t) (by rw [abs_of_pos hh'];omega)
    (mul_pos hh' (by positivity)) (dvd_mul_right _ _) _ _
  · rw [abs_of_pos hh']
    have h₁ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2:ℤ)^k)
    have h₂ := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2:ℤ)^k)
    unfold toll at hc
    linarith [show (0:ℤ) < 2^k*(v.u x+2^k*i) by positivity]
  · unfold Tide.Desc lane at hh
    rwa [show v.u x+2^k*(i+2*t)=v.u x+2^k*i+2*(2^k*t) by ring,
      show v.u x+2^k*(i+t)=v.u x+2^k*i+2^k*t by ring] at hh

private theorem quadratic (h : Deny v.p M) (hx : fee M k ≤ v.u x) :
    ∃ n : ℕ, 6*v.u x ≤ 2^k*(2^n*2^n) ∧ Run v.q (x-100) n := by
  let m := 8*v.u x/2^k
  have he := v.enough
  have hd : (0:ℤ) < 2^k := by positivity
  have hp : 0 < v.u x := by omega
  have hm : 2^k*m ≤ 8*v.u x := by
    rw [mul_comm];exact Int.ediv_mul_le _ hd.ne'
  have hu : 6*v.u x ≤ 2^k*m := by
    have h := Int.lt_ediv_add_one_mul_self (8*v.u x) hd
    change 8*v.u x < (m+1)*2^k at h
    rw [add_mul,one_mul,mul_comm m] at h
    omega
  have hcost : 4*toll (2^k) m ≤ v.u x*v.u x := by
    unfold toll
    have h₁ := mul_le_mul_of_nonneg_left hm hd.le
    have h₂ := mul_le_mul_of_nonneg_right (he.trans hx) hp.le
    linarith [show (0:ℤ) < 2^k*v.u x by positivity]
  obtain ⟨n,hn,w,_⟩ := screen v.east.inj hd (pos_of_mul_pos_right (by omega : 0 < 2^k*m) hd.le)
    hp hcost (fun a _ b _ => v.east.free a b) (v.clear h hx hm)
  exact ⟨n,hu.trans (mul_le_mul_of_nonneg_left hn hd.le),v.move w⟩

/-- Enough range to reflect a pulse or test either edge of the fourth term. -/
theorem room (lv : v.Live 0) (hx : fee M k ≤ v.u x) :
    ∃ (D : ℤ) (n : ℕ), 6*v.u x ≤ 2^k*D ∧ Access v.q (x-100) n D := by
  rcases v.east.serve with h|h
  · obtain ⟨n,hs,w⟩ := v.quadratic h hx
    exact ⟨_,n,hs,w.access⟩
  · exact h k v.r x lv hx

end Erdos195.Branch.Grid
