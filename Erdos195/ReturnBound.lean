import Erdos195.Rebound

/-!
# Chronological control with outliers

The second reflection is aimed at the *slow-slow* residue in the
fast child. Its quantile rules out a full population of early returns,
without requiring a single error-free centre.
-/

namespace Erdos195.Torrent.Scene

variable {v : Scene} {f g i j r α x : ℤ} {t T L D s u Y : ℕ}

def EarlySlow (v : Scene) (i : ℤ) (Y u : ℕ) (x : ℤ) :=
  v.OldSlow i x ∧ Y < v.m x ∧ v.p x < u

def Eligible (v : Scene) (i j : ℤ) (Y u t : ℕ) (x : ℤ) :=
  v.EarlySlow i Y u x ∧ (x/2)%2 = j ∧ t ≤ v.p x

private theorem turn {v : Scene} (hi : v.Fast i) {a : ℤ}
    (hx : v.Eligible i j Y u t x) (hY : 2*T < Y)
    (ha : v.Low t T a) (hap : a%2 = i)
    (he : ¬ Edge v.p v.n v.m i true a x)
    (hd : ¬ v.Outer i j Y (3*x-2*a)) :
    v.p (2*x-a) < u ∧ 2*Y ≤ v.m (2*x-a)+T := by
  obtain ⟨⟨⟨hx,hx'⟩,hm,hu⟩,hj,ht⟩ := hx
  obtain ⟨ha,hT⟩ := ha
  have := hi.bit
  rcases resolve (by change 2*v.m a < v.m x; omega) hap hx (ha.trans_le ht)
    hx' he with hc|hc
  · have := v.third a x
    exact ⟨hc.trans hu,by omega⟩
  · have := v.fourth a x
    have hh : (3*x-2*a)/2 = x/2+(x-a) := by omega
    exact False.elim (hd ⟨⟨by omega,hc⟩,by rw [hh]; omega,by omega⟩)

namespace Chamber

variable (B : v.Chamber f g i j t T L D s u Y r)
include B

/-- A large early slow population would reflect low points into any
chosen fast residue modulo four. -/
theorem launch (h : Many v.P ((v.down f).Eligible i j Y u t)) (ha : α%2 = i) :
    Many v.P (fun z => (v.down f).p z < u ∧ Y+2*L < (v.down f).m z ∧
      z%4 = (2*(1-i)-α)%4) := by
  let W := v.down f
  have hh : W.Net t T 16 := B.E.net.down f
  obtain ⟨x,hx,hA⟩ := clear (P := v.P) (B.hi.clear true) le_rfl (hh α) h
    (by change 65536*v.P ≤ 65536*v.P; omega) (m := 63000*v.P)
    (by change 63000*v.P+2048*v.P ≤ 65536*v.P; omega)
  have hD := B.peak.outer B.hi
  have hY := B.deep
  have hm : Many v.P (fun a => W.p (2*x-a) < u ∧ Y+2*L < W.m (2*x-a) ∧
      (2*x-a)%4 = (2*(1-i)-α)%4) := by
    apply hA.drop (hD.preimage (fun a => 3*x-2*a) (by intro x y he; dsimp at he; omega))
      (by change 128*v.P+v.P ≤ 63000*v.P; omega)
    rintro a ⟨⟨ha',hα⟩,he⟩ hd
    have hi := B.hi.bit
    have hx' := hx.1.1.1
    have hn : x%2 = 1-i := by omega
    obtain ⟨h₁,h₂⟩ := turn B.hi hx (by omega : 2*T < Y) ha' (by omega) he hd
    change 2*Y ≤ W.m (2*x-a)+T at h₂
    exact ⟨h₁,by omega,by omega⟩
  exact hm.map (fun a => 2*x-a) (by intro a b _ _ he; omega) (fun _ hx => hx)

theorem pre_slow :
    Few (132*v.P) ((v.down f).EarlySlow i Y u) := by
  let W := v.down f
  have hP := v.pos
  have hY := B.deep
  have hf := B.E.fast.bit
  have hi := B.hi.bit
  have hj := B.hj.bit
  have hd := B.peak.outer B.hi
  change Few (128*v.P) (W.Outer i j Y) at hd
  intro h
  have he : Many (3*v.P) (fun x => W.EarlySlow i Y u x ∧ (x/2)%2 = j) := by
    apply h.drop hd (by omega)
    exact fun x hx hn => ⟨hx,Classical.byContradiction (fun hh => hn ⟨hx.1,hh,hx.2.1⟩)⟩
  have hh : Many v.P (W.Eligible i j Y u t) := by
    apply he.drop B.E.early (by change v.P+v.P ≤ 3*v.P; omega)
    rintro x ⟨hx,hj⟩ hn
    have hm : Y < W.m x := hx.2.1
    exact ⟨hx,hj,le_of_not_gt (fun hl => hn ⟨by change L ≤ W.m x; omega,hl⟩)⟩
  let β := 2*(1-j)+(1-i)
  let α := β-r+2*(1-i)+f
  obtain ⟨b,hb,hb',_⟩ := B.slots.last.sample (by omega)
  have hbr := hb.angle.1
  have ha : α%2 = i := by unfold α β; omega
  have hs := B.launch hh ha
  have bad : Many (1500*v.P) (W.Outer i j Y) := by
    apply B.E.rebound (s := u) hs (by rintro x ⟨h₁,h₂,_⟩; exact ⟨h₁,by omega⟩)
      B.slots.last (fun _ hb => ⟨hb.1,hb.2.2⟩)
    rintro z w ⟨_,hz,hz'⟩ ⟨hw,hw',_⟩ ht hm
    have he : (w-z-f)%4 = β%4 := by unfold α at hz'; omega
    unfold β at he
    exact ⟨⟨by omega,ht.trans hw.old⟩,by omega,by change Y < (v.down f).m (w-z-f); omega⟩
  exact hd (bad.weaken (by omega))

theorem pre_fast :
    Few v.P (fun x => x%2 = i ∧ Y+2*L < (v.down f).m x ∧ (v.down f).p x < s) := by
  intro h
  have hf := B.E.fast.bit
  have hP := v.pos
  have bad : Many (1500*v.P) ((v.down f).EarlySlow i Y u) := by
    apply B.E.rebound (s := s) (h.weaken (Nat.le_succ _)) (by rintro _ ⟨_,h₁,h₂⟩; exact ⟨h₂,by omega⟩)
      B.slots.mid (fun _ hb => ⟨hb.1,hb.2.2.1⟩)
    rintro z b ⟨hz,hz',_⟩ ⟨hb,_,_,hu⟩ ht hm
    have := hb.angle.1
    exact ⟨⟨by omega,ht.trans hb.old⟩,by omega,ht.trans hu⟩
  exact B.pre_slow (bad.weaken (by omega))

theorem later : ((v.down f).down i).Late s (Y+2*L+1) := by
  have := B.hi.bit
  intro h
  apply B.pre_fast
  apply h.map (fun x => 2*x+i) (by intro x y _ _ he; omega)
  exact fun _ hx => ⟨by omega,hx.1,hx.2⟩

end Chamber
end Erdos195.Torrent.Scene
