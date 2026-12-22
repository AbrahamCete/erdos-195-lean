import Erdos195.BranchBank

/-!
# The two reflection channels

Having a good low representative or a good high centre is enough
to force chronology. A single representative of the first sort then
starts the positive phase. The centre test applies to all representatives.
-/

namespace Erdos195.Branch.Grid
open Beacon

variable {M : Budget} {T j i l a b : ℤ} {k n : ℕ} {v : Grid M k}

private theorem channel (h : Bank v n T 2) (lv : v.Live 1) (hf : fee M (k+1) ≤ T) (hj : Phase v.q j)
    (ha : Low v n T a) (hap : a%2=j) (hb : 32*T ≤ v.u b) (hbp : b%2 ≠ j)
    (e : v.flip.q (2*(-a)-(-b)) < v.flip.q (2*(-a)-(-b)+2) ∨
      v.flip.q (3*(-a)-2*(-b)-2) < v.flip.q (3*(-a)-2*(-b))) :
    v.q a < v.q b := by
  have hc := (fee_mono v.pos.le (show k ≤ k+1 by omega)).trans hf
  have hn := (h.trim (by decide : 1 ≤ 2)).dark (lv.trim (by decide)) hj hc
  have ha' := ha.2
  have := hj.bit
  have hw (x y : ℤ) : v.flip.u (2*(-x)-(-y)) = v.u y-2*v.u x := by
    rw [v.flip.echo,flip_u,flip_u,neg_neg,neg_neg];ring
  have hw' : v.flip.u (3*(-a)-2*(-b)) = 2*v.u b-3*v.u a := by
    rw [v.flip.fourth,flip_u,flip_u,neg_neg,neg_neg];ring
  have hne := v.inj.ne (show a ≠ b by omega)
  refine (lt_or_gt_of_ne hne).resolve_right fun he => ?_
  have hq := reflect (v := v.flip) (a := -b) (b := -a) (lv.flip.trim (by decide)) (by omega) hn (by omega) (by omega)
    (by simpa only [flip_q,neg_neg] using he) (by rw [hw];omega)
    (by simp only [flip_u,neg_neg];omega) (by rw [hw,hw'];omega) e
  have hg := hw a b
  rw [flip_q,flip_q,neg_neg] at hq
  rw [flip_u] at hg
  have := h.floor _ (hq.trans ha.1)
  omega

private theorem from_low (h : Bank v n T 2) (lv : v.Live 1) (hf : fee M (k+1) ≤ T) (hj : Phase v.q j)
    (hi : Phase (v.down j).q i) (ha : Low v n T a) (hap : a%4=j+2*(1-i))
    (hb : 32*T ≤ v.u b) (hbp : b%2 ≠ j) : v.q a < v.q b := by
  have ht := (h.down j).dark (lv.down j) hi hf
  rw [← flip_down] at ht
  have := hj.bit
  have := hi.bit
  have := ha.2
  have hd := (fee_mono v.pos.le (show k ≤ k+1 by omega)).trans hf
  have := v.enough
  have : b%2 = 1-j := by omega
  refine channel h lv hf hj ha (by omega) hb hbp (.inr (ht.incoming (by omega) ?_ (by omega)))
  rw [v.flip.sub,v.flip.fourth,flip_u,flip_u,neg_neg,neg_neg]
  omega

theorem Bank.light (h : Bank v n T 2) (lv : v.Live 1) (hf : fee M (k+1) ≤ T) (hj : Phase v.q j) :
    Signal v (128*T) j := by
  obtain ⟨i,hi⟩ := (lv.down j).phase
  obtain ⟨z,hz⟩ := h.low (j+2*(1-i))
  let a := j+2*(1-i)+2^2*z
  change v.Low n T a at hz
  have := hj.bit
  have := hi.bit
  have he : a%4 = j+2*(1-i) := by unfold a;norm_num;omega
  have := hz.2
  have hf' := (fee_mono v.pos.le (show k ≤ k+1 by omega)).trans hf
  rw [show 128*T=8*(16*T) by ring]
  refine activate (a := a) (lv.trim (by decide)) hj (by omega) ⟨by omega,by omega,fun b hb hb' => ?_⟩ (by omega)
  exact from_low h lv hf hj hi hz he (by omega) (by omega)

theorem Bank.from_slot (h : Bank v n T 2) (lv : v.Live 1) (hf : fee M (k+1) ≤ T) (hj : Phase v.q j)
    (hl : Phase (v.down (1-j)).q l) (ha : Low v n T a) (hap : a%2 = j)
    (hb : 32*T ≤ v.u b) (hbp : b%4 = 1-j+2*l) : v.q a < v.q b := by
  have ht := (h.down (1-j)).dark (lv.down (1-j)) hl hf
  rw [← flip_down] at ht
  have := hj.bit
  have := hl.bit
  have := ha.2
  refine channel h lv hf hj ha hap hb (by omega) (.inl (ht.outgoing (by omega) ?_ (by omega)))
  rw [v.flip.echo,flip_u,flip_u,neg_neg,neg_neg];omega

end Erdos195.Branch.Grid
