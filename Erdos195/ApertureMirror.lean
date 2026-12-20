import Erdos195.ApertureEcho

/-! # Opposite phases at arbitrary aperture: align two octaves -/

namespace Erdos195.Inward.View

variable {K : ℕ} {v : View K} {j T t x y δ f g : ℤ}

def octave (v : View K) (i : ℤ) := (v.quarter i).down 0

@[simp] theorem octave_u (v : View K) (i x : ℤ) :
    (v.octave i).u x = v.u (8*x+i) := by
  change (v.quarter i).u (2*x+0) = _
  rw [quarter_u,show 4*(2*x+0)+i = 8*x+i by omega]

@[simp] theorem octave_p (v : View K) (i x : ℤ) :
    (v.octave i).p x = v.p (8*x+i) := by
  change (v.quarter i).p (2*x+0) = _
  rw [quarter_p,show 4*(2*x+0)+i = 8*x+i by omega]

private theorem out (h : v.Glow T j j f) (hj : 0 ≤ j ∧ j < 2)
    (ht : t%2 = j) (hy : y%2 ≠ j) (he : 2*y+t = 8*δ+(j+2*f))
    (hu : max (2*T) 1 ≤ v.u y) (hx : 0 < (v.flip.octave t).u x)
    (hp : (v.flip.octave t).p x < v.p y) :
    (v.octave (j+2*f)).p (x+δ) < v.p y ∧
    (v.octave (j+2*f)).u (x+δ) = 2*v.u y + (v.flip.octave t).u x := by
  simp only [octave_u,octave_p,flip_u,flip_p] at hx hp ⊢
  let a := -(8*x+t)
  have hc := v.third a y
  have he' : 8*(x+δ)+(j+2*f) = 2*y-a := by unfold a; omega
  rw [he']
  refine ⟨h.echo (by unfold a; omega) hy (by unfold a at *; omega)
    (by unfold a at *; omega) (by unfold a at *; omega) hp (Or.inl ?_),
    by unfold a at *; omega⟩
  rw [show 2*y-a = j+2*f+4*(2*(x+δ)) by omega,Int.add_mul_emod_self_left]

private theorem back (h : v.flip.Glow T j (1-j) g) (hj : 0 ≤ j ∧ j < 2)
    (_hy : y%2 ≠ j) (he : 2*y+t = 8*δ+(j+2*f))
    (hy' : ∃ l : ℤ, y = -(2*g+(1-j))+4*l)
    (hu : max (2*T) 1 ≤ v.u y) (hx : 3*v.u y < (v.octave (j+2*f)).u x)
    (hp : (v.octave (j+2*f)).p x < v.p y) :
    (v.flip.octave t).p (x-δ) < v.p y ∧
    (v.flip.octave t).u (x-δ) = (v.octave (j+2*f)).u x - 2*v.u y := by
  simp only [octave_u,octave_p] at hx hp ⊢
  let a := -(8*x+(j+2*f))
  have he' : 8*(x-δ)+t = 2*(-y)-a := by unfold a; omega
  rw [he']
  have hu' : v.flip.u (-y) = -v.u y := by simp
  have hx' : v.flip.u a = -v.u (8*x+(j+2*f)) := by simp [a]
  have hp' : v.flip.p a < v.flip.p (-y) := by simpa [a] using hp
  have hc := v.flip.third a (-y)
  have hs : (3*(-y)-2*a)%4 = ((1-j)+2*(1-g))%4 := by
    obtain ⟨l,hl⟩ := hy'
    rw [show 3*(-y)-2*a = (1-j)+2*(1-g)+4*(2*g-3*l+4*x+f) by unfold a; omega,
      Int.add_mul_emod_self_left]
  have hh := h.echo (a := a) (b := -y)
    (by unfold a; omega) (by omega) (by omega) (by omega) (by omega) hp' (Or.inr hs)
  exact ⟨by simpa only [flip_p,neg_neg] using hh,by omega⟩

set_option maxHeartbeats 600000 in
theorem Phase.opposite (h : v.Phase j) (hn : v.flip.Phase j) : False := by
  have hj := h.bit
  obtain ⟨T,f,ht⟩ := h.glow j
  obtain ⟨N,g,hN⟩ := hn.glow (1-j)
  let s := -(2*g+(1-j))
  let t := j+2*f-2*s
  let U := v.flip.octave t
  let W := v.octave (j+2*f)
  obtain ⟨k,hk⟩ := W.settled
  obtain ⟨l,hl⟩ := U.settled
  obtain ⟨A,hA⟩ := hk.lift
  obtain ⟨B,hB⟩ := hl.lift
  obtain ⟨z,hz,_⟩ := U.unbounded 0 1 (max 1 B) (by decide)
  obtain ⟨y,hp,hy,i,he⟩ := v.affine_choice (U.p z+1)
    (max (max (2*T) (2*N)) (max A 1)) (s+4*(1+k-l)) 8 (by decide)
  let δ := 1+k-l+2*i
  have h₀ : t%2 = j := by unfold t s; omega
  have h₁ : y%2 ≠ j := by unfold s at he; omega
  have h₂ : 2*y+t = 8*δ+(j+2*f) := by unfold t δ; omega
  obtain ⟨b,hb,_,hmax⟩ := U.peak (v.p y) (fun _ => True) ⟨z,by omega,trivial⟩
  have hu := hmax z (by omega) trivial
  have h₃ : b%2 = l := by
    by_contra he'
    obtain ⟨c,_,hc,hc'⟩ := hB b (by omega) he'
    have := hmax c (hc.trans hb) trivial
    omega
  obtain ⟨hc,hc'⟩ := out ht hj h₀ h₁ h₂ (by omega)
    (show 0 < U.u b by omega) hb
  change W.p (b+δ) < v.p y at hc
  change W.u (b+δ) = 2*v.u y + U.u b at hc'
  obtain ⟨w,_,hw,hw'⟩ := hA (b+δ) (by omega)
    (by unfold δ; have := hk.bit; have := hl.bit; omega)
  obtain ⟨hr,hr'⟩ := back hN hj h₁ h₂ ⟨δ,by change y = s+4*δ; unfold δ; omega⟩
    (by omega) (show 3*v.u y < W.u w by omega) (hw.trans hc)
  change U.p (w-δ) < v.p y at hr
  change U.u (w-δ) = W.u w - 2*v.u y at hr'
  have := hmax _ hr trivial
  omega

end Erdos195.Inward.View
