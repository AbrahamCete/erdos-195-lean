import Erdos195.InwardStock

/-!
# A uniform transfer rule at arbitrary depth

Only low representatives on the positive ray are needed. First use them
as external markers for the negative ray, all of whose far points are new.
The negative phase then bounds predecessors of the low positive points,
which turns the same points into markers on the positive ray too.
-/

namespace Erdos195.Inward

abbrev cost : ℤ := 1125899906842624

namespace View

variable {v : View 0} {n : ℕ} {T j a b : ℤ}

private theorem reverse_active (h : v.Low n T 1) (hf : v.Floor n T)
    (hj : v.flip.Phase j) : v.flip.Sign (gain*T) j := by
  obtain ⟨hl,hd⟩ := Low.scale h le_rfl
  obtain ⟨a,ha,⟨h₁,h₂⟩,he⟩ := Net.pick h le_rfl hj.bit
  have hp := v.pos
  apply hj.activate
  refine ⟨hl,hd,-a,by omega,?_,?_,?_⟩
  · simp only [flip_u,neg_neg]; omega
  · simp only [flip_u,neg_neg]; omega
  · intro z _ hz
    simp only [flip_p,flip_u,neg_neg] at hz ⊢
    by_contra! hle
    have := hf _ (hle.trans_lt ha)
    omega

private theorem reverse_light (h : v.Low n T 2) (hf : v.Floor n T)
    (hj : v.flip.Phase j) : v.flip.Light (gain*T) j := by
  have hh := reverse_active (Net.weaken h (by decide)) hf hj
  have hp := v.pos
  have ht := Low.scale h (by decide)
  refine hh.light (by change v.V ≤ _; unfold gain; omega) (fun i _ _ => ?_)
  obtain ⟨k,hk⟩ := (v.flip.down i).phase_exists
  have he : (v.down (-i)).flip = v.flip.down i := by
    unfold flip down child
    simp only [neg_add,← mul_neg]
  rw [← he] at hk ⊢
  exact ⟨k,reverse_active (Low.child h (-i)) (hf.down _) hk⟩

private theorem prior (h : v.Low n T 2) (hf : v.Floor n T) (hj : v.Phase j)
    (ha : v.p a < n) (hu : v.V ≤ v.u a ∧ v.u a ≤ T) (he : a%2 = j)
    (hb : b%2 ≠ j) (hh : 2*gain*T ≤ v.u b) : v.p a < v.p b := by
  obtain ⟨k,hk⟩ := v.flip.phase_exists
  have ht := Low.scale h (by decide)
  have := v.pos
  have h₀ := hj.bit
  have h₁ := hk.bit
  have h₂ : k ≠ j := by rintro rfl; exact hj.opposed hk
  by_contra hn
  have hl := (v.line.total (by omega : a ≠ b)).resolve_left hn
  have hw := (reverse_light h hf hk).reflect (a := -b) (b := -a)
  have hc : v.flip.u (2*(-a)- -b) = -2*v.u a+v.u b := by
    rw [v.flip.third]
    simp only [flip_u,neg_neg]; ring
  have hs : v.flip.u (-a) = -v.u a := by simp
  unfold gain at hh hw
  have hh' := hw (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simpa [R] using hl)
  have hm := hf (-(2*(-a)- -b)) (by simpa only [flip_p,neg_neg] using
    (lt_trans hh' (show v.flip.p (-a) < n by simpa)))
  rw [flip_u] at hc
  omega

private theorem active (h : v.Low n T 2) (hf : v.Floor n T) (hj : v.Phase j) :
    v.Sign (cost*T) j := by
  obtain ⟨hl,hd⟩ := Low.scale h (by decide)
  obtain ⟨a,ha,hu,he⟩ := Net.pick h (by decide) hj.bit
  have hs := v.pos
  apply Sign.weaken (T := gain*(gain*T))
  · apply hj.activate
    refine ⟨by unfold gain; omega,by unfold gain; omega,a,he,
      by unfold gain; omega,by unfold gain; omega,?_⟩
    exact fun z hz hh => prior h hf hj ha hu he hz (by unfold gain at *; omega)
  · unfold gain cost
    omega

theorem transfer (h : v.Low n T 3) (hf : v.Floor n T) (hj : v.Phase j)
    (ha : v.p a < n) (hu : v.V ≤ v.u a ∧ v.u a ≤ T) (he : a%2 = j)
    (hb : b%2 ≠ j) (hh : cost*T ≤ v.u b) : v.p (2*b-a) < v.p b := by
  have ht := Low.scale h (by decide)
  have hs := v.pos
  have hx : v.Low n T 2 := Net.weaken h (by decide)
  have hm : v.Second (cost*T) := by
    intro i _ _
    obtain ⟨k,hk⟩ := (v.down i).phase_exists
    exact ⟨k,active (Low.child h i) (hf.down _) hk⟩
  have hl := (active hx hf hj).light (by unfold cost; omega) hm
  have hc := v.third a b
  unfold cost at hh hl
  exact hl.reflect he hb (by omega) (by omega) (by omega)
    (prior hx hf hj ha hu he hb (by unfold gain; omega))

end View
end Erdos195.Inward
