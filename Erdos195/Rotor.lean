import Erdos195.Prefix

/-!
# A finite rotor obstruction

The grid coordinates are constant integers.  An order on these points
cannot obey both the step-three return rule and its attracting-centre
consequences.  No finite search is invoked in the proof.
-/

namespace Erdos195.Rotor

def Pair (t s : ℤ) : Prop :=
  180 ≤ s ∧ s ≤ 360 ∧ 60 ≤ t-s ∧ 2*(t-s) ≤ s

/-- At each listed comparison, an earlier source forces an earlier return.
At centres the reverse iteration forces one further comparison. -/
structure Sheet (q : Ranking) : Prop where
  go (t s : ℤ) : Pair t s → q s < q t → q (3*(t-s)) < q t
  pin (t z : ℤ) : 272 ≤ t → t ≤ 448 → 4*z = 3*t → q t < q z

variable {q : Ranking}

theorem Sheet.back (h : Sheet q) (hi : Function.Injective q) (t s x : ℤ)
    (hs : Pair t s) (hx : x = 3*(t-s)) (he : q t ≤ q x) : q t < q s := by
  apply lt_of_le_of_ne (le_of_not_gt (fun hl => ?_))
  · intro hn
    have := hi hn
    unfold Pair at hs
    omega
  rw [hx] at he
  exact he.not_gt (h.go t s hs hl)

theorem Sheet.divide (h : Sheet q) (hi : Function.Injective q) (t s : ℤ)
    (hs : Pair t s) (hx : 3*s = 2*t) : q t < q s :=
  h.back hi t s t hs (by omega) le_rfl

theorem jump (hi : Function.Injective q) (h4 : FourFree q) {a b c d : ℤ}
    (hab : q a < q b) (hbc : q b < q c) (hu : a+c = 2*b) (hv : b+d = 2*c) :
    q d < q c := by
  rw [show d = 3*b-2*a by omega,show c = 2*b-a by omega]
  exact (two_sided hi h4 hab (by rwa [← show c = 2*b-a by omega])).2

theorem split (hi : Function.Injective q) (h4 : FourFree q) {a b c d : ℤ}
    (hab : q a < q b) (hcd : q c < q d) (hu : a+c = 2*b) (hv : b+d = 2*c) :
    q c < q b := by
  rcases lt_trichotomy (q b) (q c) with h | h | h
  · exact (hcd.not_ge (jump hi h4 hab h hu hv).le).elim
  · have := hi h
    have hn := ne_of_lt hab
    exact (hn (congrArg q (by omega))).elim
  exact h

/-- A contradiction using just seven pin comparisons and eleven
distinct source/target tests, besides ordinary four-avoidance. -/
theorem Sheet.impossible (h : Sheet q) (hi : Function.Injective q) (h4 : FourFree q) :
    False := by
  have a : q 360 < q 180 :=
    (h.pin 360 270 (by decide) (by decide) (by decide)).trans
      (h.divide hi 270 180 (by unfold Pair; decide) (by decide))
  have b := h.pin 432 324 (by decide) (by decide) (by decide)
  have c := h.divide hi 324 216 (by unfold Pair; decide) (by decide)
  have d : q 432 < q 540 :=
    (two_sided hi h4 b (by convert c using 2; norm_num)).1
  have e := d.trans (h.divide hi 540 360 (by unfold Pair; decide) (by decide))
  have f := h.pin 288 216 (by decide) (by decide) (by decide)
  have g : q 288 < q 360 := split hi h4 e f (by decide) (by decide)
  have j := h.pin 384 288 (by decide) (by decide) (by decide)
  have r := h.back hi 384 324 180 (by unfold Pair; decide) (by decide) (j.trans (g.trans a)).le
  have i : q 216 < q 360 := h.go 360 288 (by unfold Pair; decide) g
  have s := h.back hi 324 264 180 (by unfold Pair; decide) (by decide) (c.trans (i.trans a)).le
  have v : q 204 < q 264 := jump hi h4 r s (by decide) (by decide)
  have w : q 180 < q 264 := h.go 264 204 (by unfold Pair; decide) v
  have x := h.back hi 360 272 264 (by unfold Pair; decide) (by decide) (a.trans w).le
  have y := h.pin 272 204 (by decide) (by decide) (by decide)
  have z := h.back hi 272 184 264 (by unfold Pair; decide) (by decide) (y.trans v).le
  have up : q 360 < q 448 :=
    (two_sided hi h4 x (by convert z using 2; norm_num)).1
  have top := (h.pin 448 336 (by decide) (by decide) (by decide)).trans
    (h.pin 336 252 (by decide) (by decide) (by decide))
  have last : q 252 < q 264 := h.go 264 180 (by unfold Pair; decide) w
  exact up.not_ge (h.back hi 448 360 264 (by unfold Pair; decide) (by decide) (top.trans last).le).le

/-- One-sided contraction until a direct comparison is available.
The seed is the target itself, so no divisibility of the target by 3
and no choice of a first iterate is needed. -/
theorem attract (hi : Function.Injective q) (t z : ℤ) (hz : t ≠ z)
    (ht : 0 ≤ t)
    (move : ∀ x : ℤ, 2*t ≤ 3*x → x ≤ t → ∃ v : ℤ, 2*t ≤ 3*v ∧ v ≤ t ∧
      (q v < q t → q x < q t) ∧
      ((v-z).natAbs < (x-z).natAbs ∨ (q z < q t → q v < q t))) :
    q t < q z := by
  classical
  have hex : ∃ n : ℕ, ∃ x : ℤ, 2*t ≤ 3*x ∧ x ≤ t ∧ q t ≤ q x ∧ (x-z).natAbs = n :=
    ⟨_,t,by omega,le_rfl,le_rfl,rfl⟩
  obtain ⟨x,hx,hxt,hq,hn⟩ := Nat.find_spec hex
  obtain ⟨v,hv,hvt,go,step⟩ := move x hx hxt
  have h : q t ≤ q v := le_of_not_gt (fun hh => hq.not_gt (go hh))
  rcases step with drop | done
  · have hm := Nat.find_min' hex (m := (v-z).natAbs) ⟨v,hv,hvt,h,rfl⟩
    omega
  exact lt_of_le_of_ne (le_of_not_gt (fun hh => h.not_gt (done hh))) (fun e => hz (hi e))

end Erdos195.Rotor
