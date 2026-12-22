import Erdos195.SwellPurse

/-! # Comparison of widely separated points in a locally flat band -/

namespace Erdos195.Swell
open Erdos195.Span Flare Chord

def Near (m c x : ℤ) := c-512*m ≤ x ∧ x ≤ c+512*m

def Tranquil (p : Ranking) (m c : ℤ) :=
  Flat p (c-65536*m) (c+65536*m) (4*Q)

namespace Purse
variable {p : Ranking} {m c x y d z : ℤ} (w : Purse p m)
include w

private theorem deliver (hc : 0 ≤ c)
    (hx : Band (c-65536*m) (c+65536*m) x)
    (hy : Band (c-65536*m) (c+65536*m) y)
    (hd : Dy d) (hb : d ≤ 4*Q) (he : y = x+d*z) (ho : z%2 = 1) (hl : x < y)
    (hf : Fast p d x) (hg : ¬ Fast p d y)
    (ht : Fast p (2*d) x ∨ ¬Fast p (2*d) y) : p x < p y := by
  have hw := w.pos
  have h := w.long (a := x) (by have := hx.1;omega) hd hb
  have hz : 0 < z := pos_of_mul_pos_right (show 0 < d*z by omega) hd.pos.le
  have hn : z-0 ≤ 16*start*m := by
    have := le_mul_of_one_le_left hz.le (show 1 ≤ d from hd.pos)
    have := hx.1
    have := hy.2
    norm_num [start];omega
  let f := lane p x d
  have e₀ : f 0 = p x := by simp [f,lane]
  have ez : f z = p y := by rw [he];rfl
  have back (q : ℤ) (hq : 0 < q) (hb : q ≤ 2) (ha : ¬Fast p (q*d) y) :
      f (z-q) < f z := by
    have ht := (h.band.patch (z-q) (by omega)).either (a := z-q) (by omega) hq (by omega)
    rw [sub_add_cancel,show z-q+2*q=z+q by omega] at ht
    refine ht.resolve_right ?_
    change ¬ f z < f (z+q)
    rw [ez,show f (z+q) = p (y+q*d) by unfold f lane;rw [he];congr 1;ring]
    exact ha
  have g : f 0 < f z := by
    rcases ht with ht|ht
    · refine h.leave (by decide) hz hn (by omega) (by decide : (0:ℤ) < 2)
        (by decide) (by decide) ?_ (back 1 (by decide) (by decide) (by rwa [one_mul]))
      change f 0 < f (0+2)
      rw [e₀,show f (0+2)=p (x+2*d) by unfold f lane;congr 1;ring]
      exact ht
    refine h.arrive (by decide) hz hn (by omega) (by decide : (0:ℤ)<2)
      (by decide) (by decide) ?_ (back 2 (by decide) (by decide) ht)
    change f 0 < f (0+1)
    rw [e₀,show f (0+1)=p (x+d) by simp [f,lane]]
    exact hf
  rwa [e₀,ez] at g

theorem east (hc : 0 ≤ c) (h : Tranquil p m c)
    (hx : Near m c x) (hy : Near m c y)
    (hd : Dy d) (hb : d ≤ Q) (he : y = x+d*z) (ho : z%2 = 1) (hl : x < y)
    (hf : Fast p d x) : p x < p y := by
  let D := y-x
  let a := fun i : ℤ => x+D*i
  let F := fun q i : ℤ => Fast p (q*d) (a i)
  have hp : 0 < D := sub_pos.mpr hl
  have hw := w.pos
  have near (i : ℤ) (hi : Here i) : Band (c-65536*m) (c+65536*m) (a i) := by
    have lo := mul_le_mul_of_nonneg_left hi.1 hp.le
    have hi' := mul_le_mul_of_nonneg_left hi.2 hp.le
    unfold Near at hx hy;unfold a Chord.Band;unfold D at *;omega
  have unit (q : ℤ) (hq : Level q) : Dy (q*d) ∧ q*d ≤ 4*Q := by
    apply And.intro
    · exact Dy.mul (by rcases hq with rfl|rfl|rfl
                       · exact ⟨0,rfl⟩
                       · exact ⟨1,by decide⟩
                       · exact ⟨2,by decide⟩) hd
    · unfold Q at *;rcases hq with rfl|rfl|rfl <;> omega
  have step (i j q : ℤ) (e : ∃ t, t%2=1 ∧ j = i+q*t) :
      ∃ s : ℤ, s%2 = 1 ∧ a j = a i+q*d*s := by
    obtain ⟨t,ht,ht'⟩ := e
    refine ⟨z*t,by rw [Int.mul_emod,ht,ho];decide,?_⟩
    unfold a D
    rw [he,ht'];ring
  have wg : Scheme (stamp (lane p x D)) F := by
    refine ⟨fun _ _ g => Rill.laneInj w.inj _ hp (Int.ofNat_inj.mp g),?_,?_,?_⟩
    · intro i j h₁ h₂ h₃
      exact Rill.laneFree w.free x D i j (Int.ofNat_lt.mp h₁)
        (Int.ofNat_lt.mp h₂) (Int.ofNat_lt.mp h₃)
    · intro i j q hi hj hq e
      obtain ⟨s,hs,eq⟩ := step _ _ _ e
      obtain ⟨hd,hb⟩ := unit q hq
      exact Flat.toggle h hd.pos hd hb (near _ hi) (near _ hj) eq hs
    intro i j q hi hj hq e hij hf ht
    obtain ⟨s,hs,eq⟩ := step _ _ _ e
    obtain ⟨hd,hb⟩ := unit q (by unfold Level;omega)
    have h₁ : a i < a j := add_lt_add_right (mul_lt_mul_of_pos_left hij hp) _
    have h₂ := (Flat.toggle h hd.pos hd hb (near _ hi) (near _ hj) eq hs).not.mpr
      (not_not.mpr hf)
    apply Int.ofNat_lt.mpr
    apply w.deliver hc (near _ hi) (near _ hj) hd hb eq hs h₁ hf h₂
    unfold F at ht; rwa [←mul_assoc]
  have H := Int.ofNat_lt.mp (wg.forward (by simpa [F,a] using hf))
  simpa [lane,D] using H

end Purse

end Erdos195.Swell
