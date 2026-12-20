import Erdos195.AperturePhase

/-!
# The two usable reflection rules

One may arrange either that the third term is fast within its child,
or that the fourth term is slow within its child. Both rules apply
uniformly at all scales once the two relevant signs are active.
-/

namespace Erdos195.Inward.View

variable {K : ℕ} {v : View K} {A T i j k a b x y : ℤ}

theorem Sign.two (h : (v.down i).Sign T k) (hx : T ≤ v.u x)
    (he : x%4 = (i+2*k)%4) (hk : 0 ≤ k ∧ k < 2) : v.p x < v.p (x+2) := by
  let z := (x-i)/2
  have hz : 2*z+i = x := by unfold z; omega
  have hh := (h z (by change T ≤ v.u (2*z+i); rwa [hz])).mpr
    (by unfold z; omega)
  change v.p (2*z+i) < v.p (2*(z+1)+i) at hh
  rwa [hz,show 2*(z+1)+i = x+2 by omega] at hh

structure Glow (v : View K) (T j i k : ℤ) : Prop where
  main : v.Sign T j
  sub : (v.down i).Sign T k
  bit : 0 ≤ k ∧ k < 2
  pad : 2*v.d ≤ T
  ready : ∀ x, T ≤ v.u x → v.Room x 12

theorem Glow.edge (h : v.Glow T j i k) (hx : 2*T ≤ v.u x)
    (hxy : v.u x < v.u y) (hu : v.u y ≤ 3*v.u x) (he : x%2 = j) (hf : y%2 ≠ j)
    (hg : x%4 = (i+2*k)%4 ∨ y%4 = (i+2*(1-k))%4) :
    v.p x < v.p y := by
  have hd := h.pad
  have hp := v.step
  have ha := v.mono.lt_iff_lt.mp hxy
  have hr := h.ready x (by omega)
  rcases hg with hb|hb
  · have hm : T ≤ v.u (y-1) := by
      rw [sub_eq_add_neg,v.add,mul_neg,mul_one]; omega
    apply hr.leaving ha hu (by omega) (by decide : (0:ℤ)<2) (by decide) (by decide)
      (h.sub.two (by omega) hb h.bit)
    simpa using (h.main _ hm).mpr (by omega)
  · have hm : T ≤ v.u (y-2) := by
      rw [sub_eq_add_neg,v.add,mul_neg,mul_two]; omega
    apply hr.arriving ha hu (by omega) (by decide : (0:ℤ)<2) (by decide) (by decide)
      ((h.main _ (by omega)).mpr he)
    simpa using (h.sub.two hm (by have := h.bit; omega) h.bit)

theorem Glow.echo (h : v.Glow T j i k) (ha : a%2 = j) (hb : b%2 ≠ j)
    (ht : 2*T ≤ v.u (2*b-a)) (h₁ : v.u b < v.u (2*b-a))
    (h₂ : -v.u (2*b-a) ≤ v.u b) (he : v.p a < v.p b)
    (hg : (2*b-a)%4 = (i+2*k)%4 ∨ (3*b-2*a)%4 = (i+2*(1-k))%4) :
    v.p (2*b-a) < v.p b := by
  have hc := v.third a b
  have hd := v.fourth a b
  have hr := h.edge (y := 3*b-2*a) ht (by omega) (by omega) (by omega) (by omega) hg
  exact (v.line.total (by omega : b ≠ 2*b-a)).resolve_left (fun h' => v.free a b he h' hr)

/-- Both signs may be obtained asymptotically in any fixed node. -/
theorem Phase.glow (h : v.Phase j) (i : ℤ) :
    ∃ T k, v.Glow T j i k := by
  obtain ⟨U,hu⟩ := h.sign
  obtain ⟨k,hk,B,hb⟩ := (v.down i).settled
  obtain ⟨A,ha,hf⟩ := fare_exists K
  let T := max (max U B) (max (2*v.V) (A*v.d^(K+1)))
  have := v.step
  have := v.mesh
  have hd := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ v.d^(K+1))
  exact ⟨T,k,hu.weaken (by unfold T; omega),hb.weaken (by unfold T; omega),hk,
    by unfold T; omega,fun x hx => hf v x (by unfold T at hx; omega) (by unfold T at hx; omega)⟩

theorem Phase.lift (h : v.Phase j) :
    ∃ B : ℤ, ∀ b : ℤ, B ≤ v.u b → b%2 ≠ j →
      ∃ c : ℤ, c%2 = j ∧ v.p c < v.p b ∧ 3*v.u b ≤ 2*v.u c := by
  obtain ⟨T,k,ht⟩ := h.glow j
  let a := 2*(1-j)-(j+2*k)
  obtain ⟨U,hu⟩ := v.fence (v.p a+1)
  have hj := h.bit
  have hm := v.step
  have hd := ht.pad
  refine ⟨max (max (2*T) (U+1)) (2*v.u a),?_⟩
  intro b hb he
  have hp : v.p a < v.p b := by
    by_contra! hle
    have := hu b (by omega)
    omega
  have hc := v.third a b
  exact ⟨2*b-a,by unfold a; omega,ht.echo (by unfold a; omega) he
    (by omega) (by omega) (by omega) hp (Or.inl (by
      rw [show 2*b-a = j+2*k+4*(b/2) by unfold a; omega,Int.add_mul_emod_self_left])),by omega⟩

end Erdos195.Inward.View
