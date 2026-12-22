import Erdos195.AtollBand

/-! # A late inward triple in any odd lattice after any absolute prefix -/

namespace Erdos195.Atoll
open Reef Tide

variable {N K : ℕ} {p : Ranking} {d : ℤ}

private theorem fromPrefix (s : Script) (hn : 6 ≤ N) (hm : 6*K ≤ N)
    (hp : Function.Injective p) (h4 : FourFree p) (r : ℤ) (hd : 0 < d) (ho : Odd d)
    (k : ℕ) (u : ℤ) (T : ℕ) :
    ∃ (j : ℕ) (y z : ℤ), k ≤ j ∧ (2:ℤ)^k ∣ r+d*y-u ∧ |z| ≤ colors ∧ z%2=1 ∧
      Band s (r+d*y) k j K (416*N) ∧ Hit p N r d z T j y := by
  obtain ⟨b,hb⟩ := adjust ho k (u-r)
  let c := r+d*b
  let f := d*2^k
  let t := s.pull k c d ho
  have hf : 0 < f := by unfold f;positivity
  obtain ⟨B,hB⟩ := radius hp T
  obtain ⟨i,x,z,hz,hz',hc,hw,hy,hu,hr⟩ := turn (t.flexible hn)
    (affine_inj hp c hf.ne') (affine_fourFree h4 c f)
    (show 0 ≤ 2*|c|+B+1 by positivity)
  have ht : 0 < z*2^i*z := by
    rw [mul_right_comm];exact mul_pos (mul_self_pos.mpr (right_ne_zero_of_mul hy.ne')) (by positivity)
  obtain ⟨hs,hx,hb'⟩ := Reef.normalize (N := N) (by omega) hf hy ht hw hu
  let y := 2^k*x+b
  have he : r+d*y=c+f*x := by unfold c y f;ring
  refine ⟨k+i,y,z,by omega,?_,hz,hz',?_,?_⟩
  · rw [show r+d*y-u=d*b-(u-r)+2^k*(d*x) by unfold y;ring]
    exact dvd_add hb (dvd_mul_right _ _)
  · rw [he]
    have he' : Band t x 0 i K (416*N) :=
      fun _ _ _ _ ha hb hh => t.density hc ha hb ((Nat.mul_le_mul_left 6 hh).trans hm)
    exact he'.pull
  unfold Hit
  rw [he,show d*(z*2^(k+i))=f*(z*2^i) by unfold f;rw [pow_add];ring]
  exact ⟨hs,hx,hB _ hb',by unfold Desc at hr ⊢;ring_nf at hr ⊢;exact hr⟩

/-- All input-output statements use the absolute digits of the
starting integer, not the relative digits in the chosen lattice. -/
theorem extend (s : Script) (hn : 6 ≤ N) (hm : 6*K ≤ N)
    (hp : Function.Injective p) (h4 : FourFree p) (r : ℤ) (hd : 0 < d) (ho : Odd d)
    (k : ℕ) (u : ℤ) (J T : ℕ) :
    ∃ (j : ℕ) (y z : ℤ), k+J < j ∧ (2:ℤ)^k ∣ r+d*y-u ∧ |z| ≤ colors ∧ z%2=1 ∧
      Band s (r+d*y) k j K (416*N) ∧ Hit p N r d z T j y := by
  obtain ⟨b,hb,hc⟩ := s.fill k (J+1) u
  obtain ⟨j,y,z,hj,he,hz,hz',hv,hw⟩ :=
    fromPrefix s hn hm hp h4 r hd ho (k+(J+1)) b T
  have hs : Band s b k (k+(J+1)) K 0 := Band.perfect hc
  refine ⟨j,y,z,by omega,?_,hz,hz',?_,hw⟩
  · rw [show r+d*y-u=(r+d*y-b)+(b-u) by ring]
    exact dvd_add ((pow_dvd_pow _ (by omega)).trans he) hb
  simpa only [zero_add] using (hs.move he).join hv

end Erdos195.Atoll
