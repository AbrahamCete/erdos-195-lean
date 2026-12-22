import Erdos195.RillCount
import Erdos195.FlareSpacing
import Erdos195.RelayBridge

/-! # Local directional plates and long edges furnish the finite test -/

namespace Erdos195.Rill
open Direction Flare

variable {p : Ranking} {R : RelationZ} {O H a m : ℤ}

theorem childJump (w : Corridor R O H) (hw : 2 ≤ H) (ha : O ≤ a)
    (hj : Jump R a 1) : Jump R (a-2) 2 ∨ Jump R a 2 := by
  have hr : R (a+1) (a+1+1) := by rw [show a+1+1=a+2*1 by omega];exact hj.2
  have h₀ : R a (a+2) := w.trans hj.1 (by rwa [show a+2=a+1+1 by omega])
  have hl := w.left (a := a+1) (by omega) (by decide : (0:ℤ) < 1) (by omega)
    (by simpa using hj.1) (by decide : (0:ℤ) < 3) (by decide) (by omega)
  have hu := w.right (a := a+1) (by omega) (by decide : (0:ℤ) < 1) (by omega)
    hr (by decide : (0:ℤ) < 3) (by decide) (by omega)
  have hh := w.trans hl hu
  rw [show a+1-1*3=a+2*(-1) by omega,show a+1+1*3=a+2*2 by omega] at hh
  obtain ⟨j,A,hj₁,hj₂,_,e⟩ := w.plate ha (by decide : (0:ℤ) < 2) hw
  by_cases hn : j=1
  · have hs := (e (-1) 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).mp hh
    have := (e (-1) 0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).mpr hs
    left;unfold Jump
    rw [show a-2+2=a by omega,show a-2+2*2=a+2 by omega]
    exact ⟨by simpa only [mul_zero,add_zero,show a+2*(-1)=a-2 by omega] using this,h₀⟩
  have hn' : ¬A 2 := fun hs => w.asymm hh
    ((e 2 (-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr hs)
  right
  exact ⟨h₀,(w.total (by omega : a+2 ≠ a+2*2)).resolve_right fun g =>
    hn' ((e 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mp
      (by simpa only [mul_one] using g))⟩

/-- Only powers of two and the tiny neighbours in the spacing lemma
are needed from the long comparison service. -/
structure Edges (R : RelationZ) (O D L : ℤ) : Prop where
  enter : ∀ {x y g : ℤ}, O ≤ x → x < y → y-x ≤ D → x%2 ≠ y%2 →
    0 < g → g%2=0 → g ≤ L → R x (x+1) → R (y-g) y → R x y
  exit : ∀ {x y g : ℤ}, O ≤ x → x < y → y-x ≤ D → x%2 ≠ y%2 →
    0 < g → g%2=0 → g ≤ L → R x (x+g) → R (y-1) y → R x y

theorem Edges.panel {J : ℕ} {L : ℤ}
    (h : Edges (Earlier p) (-128) (2*m+128) L)
    (w : Run p (-128) 0) (hf : FourFree p) (h₁ : 18 ≤ L) (h₂ : 2^J ≤ L) :
    Panel J (Earlier p) m := by
  have reach : Access p (-128) 0 (2*m+128) :=
    ⟨w,fun hx hy hz hp hg he hu => h.enter hx hy hz hp hg he (hu.trans h₁),
       fun hx hy hz hp hg he hu => h.exit hx hy hz hp hg he (hu.trans h₁)⟩
  have hr : Rules (Earlier p) (2*m) := by
    constructor
    · intro i hi _
      simpa only [Rise,Earlier,sub_add_cancel] using w.either (by omega : -128 ≤ i-1)
    · intro a b ha hab hb hx hy
      have hh := reach.spacing (x := a) (y := b) (by omega)
        (fun z _ t _ => hf z t) hab hx hy
      omega
    · intro a ha _ hj
      exact childJump w.band (by norm_num) (by omega) hj
  have hstep (i : ℕ) (hi : i < J) : (2:ℤ)^(i+1) ≤ L :=
    (pow_le_pow_right₀ (by decide) hi).trans h₂
  exact ⟨hr,fun hx hu hy hv hp i hi => h.enter (by omega) (by omega) (by omega)
    hp (by positivity) (by rw [pow_succ,Int.mul_emod_left]) (hstep i hi),
    fun hx hu hy hv hp i hi => h.exit (by omega) (by omega) (by omega)
    hp (by positivity) (by rw [pow_succ,Int.mul_emod_left]) (hstep i hi)⟩

end Erdos195.Rill
