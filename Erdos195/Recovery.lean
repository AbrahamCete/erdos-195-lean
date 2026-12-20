import Erdos195.ReturnBound

/-!
# The chronological fork with many witnesses

A late deep cohort reflects the new low net. For an early cohort
the third terms would be early and too large; force the fourth terms
instead, using the original net.
-/

namespace Erdos195.Torrent.Scene

variable {v : Scene} {f g i j r β : ℤ} {t T L D s u Y : ℕ}

namespace Chamber

variable (B : v.Chamber f g i j t T L D s u Y r)
include B

theorem fourth_stock (hh : Many v.P (fun y =>
    ((v.down f).down (1-i)).Core j t Y β y ∧ ((v.down f).down (1-i)).p y < s)) :
    ((v.down f).down (1-i)).Stock j (Y+2*L+1) 16 := by
  let W := v.down f
  let V := W.down (1-i)
  intro z hz
  have hn : W.Net t T 16 := B.E.net.down f
  let R (a y : ℤ) := Edge W.p W.n W.m i true a (2*y+(1-i))
  have hr : ¬ Box v.k R := by
    intro h
    apply B.hi.clear true
    exact (Box.left (R := fun x y => Edge W.p W.n W.m i true y x)
      (u := fun y => 2*y+(1-i)) (by intro a b he; dsimp at he; omega) h.flip).flip
  obtain ⟨y,⟨⟨⟨hy,hy'⟩,hm,ht,hβ⟩,hs⟩,hA⟩ :=
    clear hr (P := v.P) le_rfl (hn (3*β+1-i-z)) hh
      (by change 65536*v.P ≤ 65536*v.P; omega)
      (m := 63000*v.P) (by change 63000*v.P+2048*v.P ≤ 65536*v.P; omega)
  let b := 2*y+(1-i)
  change W.p b < W.n at hy'
  change Y ≤ W.m b at hm
  change t ≤ W.p b at ht
  change W.p b < s at hs
  have hi := B.hi.bit
  have hj := B.hj.bit
  have hb : b%2 ≠ i := by unfold b; omega
  have hY := B.deep
  have he := B.pre_fast.preimage (fun a => 2*b-a)
    (by intro x y he; dsimp at he; omega)
  have hc : Many (62000*v.P) (fun a =>
      V.High (Y+2*L+1) (3*y+1-i-a) ∧ (3*y+1-i-a)%16 = z%16) := by
    apply hA.drop he (by omega)
    rintro a ⟨⟨⟨ha,ha'⟩,hmod⟩,hclear⟩ hbad
    have hap : a%2 = i := by omega
    change W.p a < t at ha
    change W.m a ≤ T at ha'
    change ¬ Edge W.p W.n W.m i true a b at hclear
    rcases resolve (by change 2*W.m a < W.m b; omega) hap hb (ha.trans_le ht)
      hy' hclear with hc|hd
    · have := W.third a b
      exact False.elim (hbad ⟨by omega,by change Y+2*L < W.m (2*b-a); omega,hc.trans hs⟩)
    · have h₄ := W.fourth a b
      have hh : 3*b-2*a = 2*(3*y+1-i-a)+(1-i) := by unfold b; omega
      rw [hh] at hd h₄
      exact ⟨⟨hd,by change Y+2*L+1 ≤ W.m (2*(3*y+1-i-a)+(1-i)); omega⟩,by omega⟩
  exact hc.map (fun a => 3*y+1-i-a) (by intro x y _ _ he; omega) (fun _ hx => hx)

theorem refill :
    ((v.down f).down (1-i)).Stock j (Y+2*L+1) 16 := by
  let W := v.down f
  let V := W.down (1-i)
  have hY := B.deep
  obtain ⟨β,hc⟩ := B.peak.late (B.E.early.down (1-i)) (by omega)
  have hm : Many (2*v.P) (V.Core j t Y β) := hc
  rcases hm.either (k := v.P) (m := v.P) (by omega)
    (R := fun y => V.Core j t Y β y ∧ V.p y < s) (S := V.Core j s Y β)
    (by
      intro y hy
      rcases lt_or_ge (V.p y) s with h|h
      · exact .inl ⟨hy,h⟩
      · exact .inr ⟨hy.1,hy.2.1,h,hy.2.2.2⟩) with he|hl
  · exact B.fourth_stock he
  · have hn : V.Net s (2*L+T) 16 := (B.E.lift B.slots.early).down (1-i)
    have h := stock B.hj hn (by decide) (by decide) hl B.peak.cap' (by omega)
    exact h.weaker (by omega)

theorem descend :
    ∃ L', L < L' ∧ (v.down f).Gear i j s (2*L+T) L' Y := by
  have hY := B.deep
  have hsu : s ≤ u := by
    obtain ⟨b,_,_,hb,hb'⟩ := B.slots.mid.sample (by have := v.pos; omega)
    omega
  obtain ⟨L',hL',h⟩ := assemble B.hi B.hj (B.E.lift B.slots.early)
    B.peak B.refill (by omega) (by omega) B.later
    (B.pre_slow.mono (fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.trans_le hsu⟩))
  exact ⟨_,by omega,h⟩

end Chamber

theorem Gear.grow (E : v.Gear f g t T L D) (n : ℕ) :
    ∃ x, v.p x < v.n ∧ L+n ≤ v.m x := by
  induction n generalizing v f g t T L D with
  | zero =>
    obtain ⟨r,hc⟩ := E.core
    obtain ⟨x,hx⟩ := hc.sample v.pos
    exact ⟨_,hx.1.2,hx.2.1⟩
  | succ n ih =>
    obtain ⟨i,j,s,u,Y,r,B⟩ := E.chamber
    obtain ⟨L',hl,E'⟩ := B.descend
    obtain ⟨x,hx,hm⟩ := ih E'
    exact ⟨2*x+f,hx,by change L'+n ≤ v.m (2*x+f) at hm; omega⟩

theorem impossible (E : v.Gear f g t T L D) : False := by
  classical
  let A := (finite_pre v.inj v.n).toFinset
  obtain ⟨x,hx,hm⟩ := E.grow (A.sup v.m+1)
  have ha : x ∈ A := (finite_pre v.inj v.n).mem_toFinset.mpr hx
  have := Finset.le_sup (f := v.m) ha
  omega

end Erdos195.Torrent.Scene
