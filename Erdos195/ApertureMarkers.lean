import Erdos195.ApertureMirror

/-!
# Creating markers from a floor

A floor immediately gives all reflected markers. On the positive side
only one marker is needed, and its residue modulo four can be chosen
to put the *fourth* point of a putative reverse reflection in a slow slot.
-/

namespace Erdos195.Inward.View

variable {K n : ℕ} {v : View K} {A T a b i j k : ℤ}

theorem Phase.reverse (h : v.Phase j) : v.flip.Phase (1-j) := by
  obtain ⟨l,hl⟩ := v.flip.settled
  have hn : l ≠ j := by rintro rfl; exact h.opposite hl
  rwa [show 1-j = l by have := h.bit; have := hl.bit; omega]

theorem switch (v : View K) (i : ℤ) : (v.down (-i)).flip = v.flip.down i := by
  unfold flip down child
  simp only [neg_add,← mul_neg]

theorem Fare.bound (u : Fare K A) (hv : v.V ≤ T) : 1000*T ≤ A*T :=
  mul_le_mul_of_nonneg_right u.1 (by have := v.pos; omega)

private theorem reflect_sign (u : Fare K A) (h : v.Low n T 1)
    (fund : v.Funds T 1) (hf : v.Floor n T)
    (hj : v.flip.Phase j) : v.flip.Sign (2*(A*T)) j := by
  obtain ⟨hl,hd⟩ := Low.scale h le_rfl
  obtain ⟨a,ha,⟨h₁,h₂⟩,he⟩ := Net.pick h le_rfl hj.bit
  have hp := v.pos
  rw [← mul_assoc]
  refine hj.ignite u ?_ fund.pay
  refine ⟨hl,hd,-a,by omega,?_,?_,?_⟩
  · simp only [flip_u,neg_neg]; omega
  · simp only [flip_u,neg_neg]; omega
  · intro z _ hz
    simp only [flip_p,flip_u,neg_neg] at hz ⊢
    by_contra! hle
    have := hf _ (hle.trans_lt ha)
    omega

theorem reflected (u : Fare K A) (h : v.Low n T 2)
    (fund : v.Funds T 2) (hf : v.Floor n T)
    (hj : v.flip.Phase j) (hk : (v.flip.down i).Phase k) :
    v.flip.Glow (2*(A*T)) j i k := by
  have hr := reflect_sign u (Net.weaken h (by decide)) (fund.weaken (by decide)) hf hj
  obtain ⟨hl,hd⟩ := Low.scale h (by decide)
  have := v.pos
  have := u.bound hl
  refine ⟨hr,?_,hk.bit,by change 2*v.d ≤ _; omega,fun x hx =>
    u.ready (v := v.flip) hl fund.pay (by omega)⟩
  rw [← v.switch] at hk ⊢
  exact reflect_sign u (Low.child h (-i)) (fund.child _) (hf.down _) hk

/-- The arithmetic of the slow slot and its fourth term. -/
theorem slot_end {j k a b : ℤ} (_hj : 0 ≤ j ∧ j < 2)
    (ha : a%2 = j) (hb : b%4 = 2*k+(1-j)) :
    (3*b-2*a)%4 = ((1-j)+2*(1-k))%4 := by
  rw [show 3*b-2*a = (1-j)+2*(1-k)+4*(3*(b/4)-a/2+2*k-j) by omega,
    Int.add_mul_emod_self_left]

/-- Any usable negative echo forces the low point to precede the high one. -/
theorem early (u : Fare K A) (h : v.Low n T 2)
    (fund : v.Funds T 2) (hf : v.Floor n T)
    (hj : v.Phase j) (hk : (v.flip.down i).Phase k)
    (ha : v.p a < n) (hu : v.V ≤ v.u a ∧ v.u a ≤ T) (he : a%2 = j)
    (hb : b%2 ≠ j) (hh : 8*(A*T) ≤ v.u b)
    (hg : (2*(-a)- -b)%4 = (i+2*k)%4 ∨
      (3*(-a)-2*(-b))%4 = (i+2*(1-k))%4) : v.p a < v.p b := by
  obtain ⟨hl,_⟩ := Low.scale h (by decide)
  have := v.pos
  have := u.bound hl
  have := hj.bit
  by_contra hn
  have hlt : a ≠ b := by omega
  have hm := (v.line.total hlt).resolve_left hn
  have hw := (reflected u h fund hf hj.reverse hk).echo (a := -b) (b := -a)
  have hc : v.flip.u (2*(-a)- -b) = -2*v.u a+v.u b := by
    rw [v.flip.third]
    simp only [flip_u,neg_neg]; ring
  have hs : v.flip.u (-a) = -v.u a := by simp
  have negbit (m : ℤ) : (-m)%2 = m%2 := by
    rw [show -m = m+2*(-m) by omega,Int.add_mul_emod_self_left]
  have hh' := hw (by rw [negbit]; omega) (by rw [negbit]; omega) (by omega) (by omega) (by omega)
    (by simpa [R] using hm) hg
  have hp := hf (-(2*(-a)- -b)) (by simpa only [flip_p,neg_neg] using
    (lt_trans hh' (show v.flip.p (-a) < n by simpa)))
  rw [flip_u] at hc
  omega

theorem active (u : Fare K A) (h : v.Low n T 2)
    (fund : v.Funds T 2) (hf : v.Floor n T) (hj : v.Phase j) :
    v.Sign (8*(A*(A*T))) j := by
  obtain ⟨hl,hd⟩ := Low.scale h (by decide)
  obtain ⟨k,hk⟩ := (v.flip.down j).settled
  obtain ⟨a,ha,hu,l,he⟩ := h (-(2*k+j))
  norm_num at he
  have hm := u.bound hl
  have hs := v.pos
  have hb := hj.bit
  have hh := hk.bit
  have he' : (-a)%4 = 2*k+j := by omega
  rw [show 8*(A*(A*T)) = 2*A*(4*(A*T)) by ring]
  refine hj.ignite u ?_ (fund.pay.trans (by omega))
  refine ⟨by omega,by omega,a,by omega,by omega,by omega,?_⟩
  intro b hp hx
  apply early u h fund hf hj hk ha hu (by omega) hp (by omega)
  right
  simpa only [sub_sub_cancel] using slot_end (a := -b) (b := -a) (k := k)
    (show 0 ≤ 1-j ∧ 1-j < 2 by omega) (by omega) (by rwa [sub_sub_cancel])

end Erdos195.Inward.View
