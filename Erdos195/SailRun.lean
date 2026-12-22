import Erdos195.SailJump

/-!
# An arbitrary number of long hops, using only one child

The outer induction counts paid hops, the inner one counts free
shortenings. In a reflected pair the only possible direct advance
is at the endpoint that was reflected.
-/

namespace Erdos195.Sail
open Chord

variable {p : Ranking} {x y L U r G Q : ℤ} {n : ℕ}

private theorem bridge (hp : Function.Injective p) (h4 : Guard p L U 2)
    (f : Flat p L U 2) (c : Pilot p L U r Q) (hr : 0 ≤ r ∧ r < 2)
    (w : Pad L U r (margin G (n+1)) x y) (hq : 1 ≤ Q)
    (ho : (y-x)%2 = 1) (hl : 1 < |y-x|) (hg : |y-x| ≤ G)
    (hb : 2*|y-x| ≤ (n+1)*Q+2) (hf : Fast p 1 x)
    (ih : Run p L U r Q G n) (sh : Shorter p L U r G (n+1) |y-x|) :
    p x < p y := by
  have hw := margin_big (G := G) (by omega) (n+1)
  have ix := w.near hr ho hg hw
  have iy := w.swap.near hr (by omega) (by rwa [abs_sub_comm]) hw
  have bounds : Band L U (2*x-y) ∧ Band L U (2*y-x) := by
    have := abs_le.mp hg
    by_cases h : x%2 = r
    · have := w.1 h
      unfold Core Band at *;omega
    have := w.2 (by omega)
    unfold Core Band at *;omega
  have leave (a : ℤ) (ia : Band L U a) (ea : |y-a| = |y-x|)
      (ha : |a-x| ≤ 2*G) (pa : a%2=x%2) (fa : Fast p 1 a) (ta : Fast p 2 a) :
      p a < p y := by
    obtain ⟨v,hv,d,e,j,_⟩ := jump hp f c hr w ha pa ia hq (by omega)
      (by omega) (by omega) (by rwa [ea])
    rw [ea] at d
    exact (j ta).trans (d.apply ih sh hv (e.mpr fa))
  have arrive (a : ℤ) (ia : Band L U a) (ea : |x-a| = |y-x|)
      (ha : |a-y| ≤ 2*G) (pa : a%2=y%2) (ta : ¬Fast p 2 a) :
      p x < p a := by
    obtain ⟨v,hv,d,_,_,j⟩ := jump hp f c hr w.swap ha pa ia hq (by omega)
      (by omega) (by omega) (by rwa [ea])
    rw [ea] at d
    exact (d.swap.apply ih sh (by omega) hf).trans (j ta)
  by_cases tx : Fast p 2 x
  · exact leave x ix rfl (by rw [sub_self,abs_zero];omega) rfl hf tx
  by_cases ty : Fast p 2 y
  · refine Beacon.reflect_guard hp h4 f ix iy bounds.1 bounds.2 ho hf ?_ ?_ ?_
    · exact fun _ t => (t.elim tx (fun h => h ty)).elim
    · rintro _ (t|t)
      · exact (tx t).elim
      exact arrive _ bounds.1 (by rw [show x-(2*x-y)=y-x by omega])
        (by have := abs_le.mp hg;apply abs_le.mpr;omega) (by omega) t
    · rintro h (t|t)
      · exact leave _ bounds.2 (by rw [show y-(2*y-x)=x-y by omega,abs_sub_comm])
          (by have := abs_le.mp hg;apply abs_le.mpr;omega) (by omega) h t
      exact (t ty).elim
  exact arrive y iy (abs_sub_comm _ _) (by rw [sub_self,abs_zero];omega) rfl ty

theorem run (hp : Function.Injective p) (h4 : Guard p L U 2) (f : Flat p L U 2)
    (c : Pilot p L U r Q) (hr : 0 ≤ r ∧ r < 2) (hq : 1 ≤ Q) (n : ℕ) :
    Run p L U r Q G n := by
  have unit (k : ℕ) (u v : ℤ) (w : Pad L U r (margin G k) u v)
      (ho : (v-u)%2 = 1) (hg : |v-u| ≤ G) (hs : |v-u| ≤ 1) :
      Fast p 1 u → p u < p v := by
    have hw := margin_big (G := G) (by rw [abs_eq_max_neg] at hg;omega) k
    exact f.unit hp (by decide : (0:ℤ)<1) Beacon.one (by decide) u v (v-u)
      (w.near hr ho hg hw) (w.swap.near hr (by omega) (by rwa [abs_sub_comm]) hw)
      (by ring) ho hs
  induction n with
  | zero =>
    intro x y w ho hg hb
    rw [Nat.cast_zero,zero_mul] at hb
    exact unit _ _ _ w ho hg (by omega)
  | succ n ih =>
    suffices h : ∀ s : ℕ, ∀ x y, Pad L U r (margin G (n+1)) x y → (y-x)%2 = 1 →
        |y-x| ≤ G → 2*|y-x| ≤ (n+1)*Q+2 → |y-x| ≤ s → Fast p 1 x → p x < p y by
      intro x y w ho hg hb
      rw [Nat.cast_succ] at hb
      exact h (y-x).natAbs x y w ho hg hb (by rw [abs_eq_max_neg];omega)
    intro s
    induction s with
    | zero =>
      intro x y _ ho _ _ hs
      rw [abs_eq_max_neg] at hs;omega
    | succ s sub =>
      intro x y w ho hg hb hs hf
      by_cases hl : |y-x| ≤ 1
      · exact unit _ _ _ w ho hg hl hf
      apply bridge hp h4 f c hr w hq ho (by omega) hg hb hf ih
      intro a b d o l
      exact sub a b d o (by omega) (by omega) (by omega)

end Erdos195.Sail
