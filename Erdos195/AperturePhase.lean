import Erdos195.AperturePulse

/-! # Eventual phases and their uniform activation at any aperture -/

namespace Erdos195.Inward.View

variable {K : ℕ} {v : View K} {A T j x : ℤ}

private theorem palette (v : View K) : ∃ T : ℤ, v.V ≤ T ∧ v.d^(K+1) ≤ T ∧
    ∀ a : ℤ, -100 ≤ a → a ≤ 101 → -T ≤ v.u a ∧ v.u a ≤ T ∧
      ∀ z, z%2 ≠ a%2 → 2*T ≤ v.u z → v.p a < v.p z := by
  let S := Finset.Icc (-100:ℤ) 101
  let n := S.sup v.p + 1
  obtain ⟨B,hB⟩ := v.fence n
  let T := max (max v.V (v.d^(K+1))) B
  refine ⟨T,by unfold T; omega,by unfold T; omega,fun a ha hb => ?_⟩
  have hn : v.p a < n := Nat.lt_succ_of_le (Finset.le_sup (f := v.p) (Finset.mem_Icc.mpr ⟨ha,hb⟩))
  have := v.pos
  have := hB a hn
  refine ⟨by unfold T; omega,by unfold T; omega,fun z _ hz => ?_⟩
  by_contra! h
  have := hB z (h.trans_lt hn)
  unfold T at hz; omega

private theorem quiet_patch (v : View K) :
    ∃ B : ℤ, ∀ x : ℤ, B ≤ v.u x →
      (v.p x < v.p (x+1) ↔ ¬ v.p (x+1) < v.p (x+2)) := by
  obtain ⟨A,h⟩ := fare_exists K
  obtain ⟨T,hv,hd,hT⟩ := v.palette
  refine ⟨2*A*T,fun x hx => ?_⟩
  have := v.mesh.trans hd
  have h₀ := v.pos
  have hm := mul_le_mul_of_nonneg_right h.1 (show 0 ≤ T by omega)
  have hc : A*T ≤ v.u x := by rw [mul_assoc] at hx; omega
  constructor
  · intro hr hs
    let a := 100+(1-x%2)
    let b := x%2
    let c := -100+(1-x%2)
    obtain ⟨ha,ha',ha''⟩ := hT a (by unfold a; omega) (by unfold a; omega)
    obtain ⟨hb,hb',hb''⟩ := hT b (by unfold b; omega) (by unfold b; omega)
    obtain ⟨hc₁,hc₂,hc₃⟩ := hT c (by unfold c; omega) (by unfold c; omega)
    obtain ⟨l,hl,hl',hl₁,hl₂⟩ := h.reflect_rise hv hd ha ha' ha'' hx (by unfold a; omega) hr
    rw [show x+2 = x+1+1 by omega] at hs
    obtain ⟨m,hm₁,hm₂,hm₃,hm₄⟩ := h.reflect_rise hv hd hb hb' hb''
      (hx.trans (v.mono.monotone (by omega : x ≤ x+1))) (by unfold b; omega) hs
    obtain ⟨r,hr₁,hr₂,hr₃,hr₄⟩ := h.reflect_rise hv hd hc₁ hc₂ hc₃ hx (by unfold c; omega) hr
    have hu := v.mono.monotone hl
    rw [sub_eq_add_neg,v.add,v.third,show v.d*(-7) = -7*v.d by ring] at hu
    obtain ⟨H,hh,w⟩ := (h.ready hv hd (show A*T ≤ v.u l by omega)).unit
    unfold a b c at *
    exact w.zigzag le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) hl₂ hm₄ hr₄
  · intro hn
    obtain ⟨H,hh,w⟩ := (h.ready hv hd hc).unit
    have := (w.patch x le_rfl).either (a := x) (by omega) (by decide : (0:ℤ) < 1)
      (by omega)
    exact this.resolve_right (by simpa only [R,show (2:ℤ)*1 = 2 by decide] using hn)

theorem settled (v : View K) : ∃ j : ℤ, v.Phase j := by
  obtain ⟨T,ht⟩ := v.quiet_patch
  obtain ⟨b,hb,_⟩ := v.unbounded 0 1 T (by decide)
  let j := if v.p b < v.p (b+1) then b%2 else 1-b%2
  have hj : 0 ≤ j ∧ j < 2 := by unfold j; split <;> omega
  have hh (n : ℕ) : v.p (b+n) < v.p (b+n+1) ↔ (b+(n:ℤ))%2 = j := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,add_zero]
      unfold j; split <;> omega
    | succ n ih =>
      have h := ht (b+n) (hb.trans (v.mono.monotone (by omega)))
      rw [show b+((n+1:ℕ):ℤ) = b+(n:ℤ)+1 by omega,
        show b+(n:ℤ)+1+1 = b+(n:ℤ)+2 by omega]
      omega
  refine ⟨j,hj,v.u b,fun y hy => ?_⟩
  have hby := v.mono.le_iff_le.mp hy
  have he := hh (y-b).toNat
  rwa [show b+((y-b).toNat:ℤ) = y by omega] at he

theorem Phase.ignite (hj : v.Phase j) (h : Fare K A) (u : v.Marker T j)
    (hd : v.d^(K+1) ≤ T) :
    v.Sign (2*A*T) j := by
  obtain ⟨U,hu⟩ := hj.sign
  have hv := u.level
  have := u.mesh
  obtain ⟨a,ha,ha',ha'',he⟩ := u.point
  have hm := mul_le_mul_of_nonneg_right h.1 (show 0 ≤ T by have := v.pos; omega)
  have hl := v.pos
  have forbid (n : ℕ) (x : ℤ) (hx : 2*A*T ≤ v.u x) (ho : U ≤ v.u x+n)
      (hp : x%2 ≠ j) (hr : v.p x < v.p (x+1)) : False := by
    induction n generalizing x with
    | zero => exact hp ((hu x (by omega)).mp hr)
    | succ n ih =>
      obtain ⟨y,hy,_,hy',hy''⟩ := h.reflect_rise hv hd ha' ha''
        (by rwa [ha]) hx (by omega) hr
      have ht := v.mono.monotone hy
      rw [sub_eq_add_neg,v.add,v.third,show v.d*(-7) = -7*v.d by ring] at ht
      rw [mul_assoc] at hx ih
      exact ih y (by omega) (by omega) (by omega) hy''
  intro x hx
  have hh (z : ℤ) (hz : x ≤ z) (hp : z%2 ≠ j) : ¬ v.p z < v.p (z+1) :=
    forbid (U-v.u z).toNat z (hx.trans (v.mono.monotone hz)) (by omega) hp
  constructor
  · exact fun he' => by_contra fun hp => hh x le_rfl hp he'
  · intro h'
    have hc : A*T ≤ v.u x := by rw [mul_assoc] at hx; omega
    obtain ⟨H,hw,w⟩ := (h.ready hv hd hc).unit
    have := (w.patch x le_rfl).either (a := x) (by omega) (by decide : (0:ℤ) < 1)
      (by omega)
    apply this.resolve_right
    rw [show x+2*1 = x+1+1 by omega]
    exact hh (x+1) (by omega) (by omega)

end Erdos195.Inward.View
