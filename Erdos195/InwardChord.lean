import Erdos195.InwardPhase

/-!
# Forward comparisons up to the factor three

The short-chord induction uses no falling triples except at y,y+d,y+2d
with y+d at most three times as far out as y. Measuring on the original
axis gives exactly the aperture five used in the obstruction.
-/

namespace Erdos195.Inward.View

variable {v : View 0} {T j x y : ℤ}

def Light (v : View 0) (T j : ℤ) := ∀ x y, T ≤ v.u x → v.u x < v.u y →
  v.u y ≤ 3*v.u x → x%2 = j → y%2 ≠ j → v.p x < v.p y

def Second (v : View 0) (T : ℤ) :=
  ∀ i : ℤ, 0 ≤ i → i < 2 → ∃ k, (v.down i).Sign T k

theorem Light.weaken (h : v.Light T j) {B : ℤ} (hb : T ≤ B) : v.Light B j :=
  fun x y hx => h x y (hb.trans hx)

private theorem repeat_two (h : v.Second T)
    (hx : T ≤ v.u x) (hy : T ≤ v.u y) (he : x%4 = y%4) :
    v.p x < v.p (x+2) ↔ v.p y < v.p (y+2) := by
  let i := x%2
  obtain ⟨k,hk⟩ := h i (by unfold i; omega) (by unfold i; omega)
  have heq : y%2 = i := by unfold i; omega
  have ha (a : ℤ) (hi : a%2 = i) (hl : T ≤ v.u a) :
      v.p a < v.p (a+2) ↔ (a/2)%2 = k := by
    have hh := hk (a/2) (by
      change T ≤ v.u (2*(a/2)+i)
      rwa [show 2*(a/2)+i = a by omega])
    change v.p (2*(a/2)+i) < v.p (2*(a/2+1)+i) ↔ (a/2)%2 = k at hh
    rwa [show 2*(a/2)+i = a by omega, show 2*(a/2+1)+i = a+2 by omega] at hh
  rw [ha x rfl hx,ha y heq hy,show (x/2)%2 = (y/2)%2 by omega]

private theorem far_chord (ht : v.V ≤ T) (h : v.Sign T j) (hs : v.Second T)
    (n : ℕ) {d : ℤ} (hd : d = 2*(n:ℤ)+1)
    (hx : T ≤ v.u x) (hw : v.d*d ≤ 2*v.u x) (he : x%2 = j) :
    v.p x < v.p (x+d) := by
  induction n generalizing d x with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_add] at hd
    exact (by rw [hd]; exact (h x hx).mpr he)
  | succ n ih =>
    have hd' : d-2 = 2*(n:ℤ)+1 := by omega
    have h₀ : 0 < d := by omega
    have hh := mul_le_mul_of_nonneg_left (show d-2 ≤ d by omega) v.step.le
    have h₁ := v.mono.monotone (show x ≤ x+2 by omega)
    have h₂ := v.mono.monotone (show x ≤ x+2*d-2 by omega)
    have ha := ih (x := x+2) hd' (by omega) (by omega) (by omega)
    rw [show x+2+(d-2) = x+d by omega] at ha
    have hb := ih (x := x+2*d-2) hd' (by omega) (by omega) (by omega)
    have hc : v.p (x+2*d-2) < v.p (x+d) := by
      have hf := v.rise (x+2) (d-2) (by omega)
      rw [show x+2+(d-2) = x+d by omega,show x+2+2*(d-2) = x+2*d-2 by omega,
        show x+2+3*(d-2) = x+2*d-2+(d-2) by omega] at hf
      exact (v.line.total (by omega : x+d ≠ x+2*d-2)).resolve_left
        (fun hh' => hf ha hh' hb)
    by_contra hn
    have hu := (v.line.total (by omega : x ≠ x+d)).resolve_left hn
    have hz : Zone v.u v.V x d := by
      left
      rw [v.add x (2*d), show v.d*(2*d) = 2*(v.d*d) by ring]
      exact ⟨h₀,by omega,by simp only [Nat.cast_zero, zero_mul, zero_add]; omega,.inl rfl⟩
    have hv := (v.line.total (by omega : x+d ≠ x+2*d)).resolve_right
      (fun hh' => v.avoid x d hz hh' hu)
    have ht' := repeat_two (y := x+2*d-2) hs hx (by omega) (by omega)
    rw [show x+2*d-2+2 = x+2*d by omega] at ht'
    exact not_lt_of_ge ((lt_trans ha hu).le) (ht'.mpr (lt_trans hc hv))

theorem Sign.light (h : v.Sign T j) (ht : v.V ≤ T) (hs : v.Second T) : v.Light T j := by
  intro x y hx hxy hw he he'
  have := v.mono.lt_iff_lt.mp hxy
  have ht' := v.add x (y-x)
  rw [show x+(y-x) = y by omega] at ht'
  have hh := far_chord ht h hs ((y-x)/2).toNat (x := x) (d := y-x) (by omega)
    hx (by omega) he
  rwa [show x+(y-x) = y by omega] at hh

theorem Phase.light (h : v.Phase j) : ∃ T : ℤ, v.Light T j := by
  obtain ⟨T,ht⟩ := h.sign
  obtain ⟨a,_,A,ha⟩ := (v.down 0).phase_exists
  obtain ⟨b,_,B,hb⟩ := (v.down 1).phase_exists
  let U := max (max A B) (max T v.V)
  refine ⟨U, (ht.weaken (B := U) (by unfold U; omega)).light
    (by unfold U; omega) (fun i hi hj => ?_)⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact ⟨a,ha.weaken (by unfold U; omega)⟩
  · exact ⟨b,hb.weaken (by unfold U; omega)⟩

end Erdos195.Inward.View
