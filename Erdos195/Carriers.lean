import Erdos195.Refraction

/-!
# Reserves for a descent

There are two quantiles. The slow quantile controls the whole node;
the smaller error allowance in the slow-slow grandchild leaves room
for losses in the chronological argument.
-/

namespace Erdos195.Torrent.Scene

variable {v : Scene} {f g a b x y r : ℤ} {t T H D L : ℕ}

def Angle (f g b : ℤ) := b%2 ≠ f ∧ (b/2)%2 = g

def Outer (v : Scene) (f g : ℤ) (D : ℕ) (b : ℤ) :=
  v.OldSlow f b ∧ (b/2)%2 ≠ g ∧ D < v.m b

theorem Peak.outer (hf : v.Fast f) (hy : (v.down (1-f)).Peak g D) :
    Few (128*v.P) (v.Outer f g D) := by
  have := hf.bit
  intro h
  apply hy.cap
  apply h.map (fun x => x/2)
  · rintro a b ⟨⟨ha,_⟩,_⟩ ⟨⟨hb,_⟩,_⟩ he
    omega
  · rintro a ⟨⟨ha,ha'⟩,hp,hm⟩
    change ((a/2)%2 ≠ g ∧ v.p (2*(a/2)+(1-f)) < v.n) ∧ D < v.m (2*(a/2)+(1-f))
    rw [show 2*(a/2)+(1-f) = a by omega]
    exact ⟨⟨hp,ha'⟩,hm⟩

structure Post (v : Scene) (f g : ℤ) (t T L D : ℕ) (b : ℤ) : Prop where
  angle : Angle f g b
  old : v.p b < v.n
  late : t ≤ v.p b
  high : 2*T < v.m b
  above : D < v.m b
  bounded : v.m b ≤ L

structure Gear (v : Scene) (f g : ℤ) (t T L D : ℕ) : Prop where
  fast : v.Fast f
  inner : (v.down (1-f)).Fast g
  net : v.Net t T 32
  big : 3*T < L
  cap : Few (512*v.P) (fun x => v.OldSlow f x ∧ L < v.m x)
  core : ∃ r, Many v.P (v.Core f t L r)
  early : (v.down f).Late t L
  guard : Few (128*v.P) (v.Outer f g D)
  posts : ∀ r : ℤ, Angle f g r →
    Many (60000*v.P) (fun b => v.Post f g t T L D b ∧ b%32 = r%32)

theorem Stock.lift (hf : v.Fast f) (h : (v.down (1-f)).Stock g H 16)
    (hr : Angle f g r) :
    Many (62000*v.P) (fun b =>
      v.OldSlow f b ∧ H ≤ v.m b ∧ Angle f g b ∧ b%32 = r%32) := by
  have := hf.bit
  obtain ⟨hr,hr'⟩ := hr
  apply (h _ hr').map (fun x => 2*x+(1-f)) (by intro a b _ _ he; omega)
  rintro a ⟨⟨ha,ht⟩,he⟩
  exact ⟨⟨by omega,ha⟩,ht,⟨by omega,by omega⟩,by omega⟩

/-- Turn incoming stock into a self-contained state. -/
theorem assemble (hf : v.Fast f) (hg : (v.down (1-f)).Fast g) (hn : v.Net t T 32)
    (hd : (v.down (1-f)).Peak g D) (hs : (v.down (1-f)).Stock g H 16)
    (hH : 3*T < H) (hD : D < H)
    (he : (v.down f).Late t H)
    (hpre : Few (132*v.P) (fun x => v.OldSlow f x ∧ D < v.m x ∧ v.p x < t)) :
    ∃ L ≥ H, v.Gear f g t T L D := by
  have := hf.bit
  have := hg.bit
  have hp := v.pos
  have hr : Angle f g (2*g+1-f) := by unfold Angle; omega
  have hi : Many (512*v.P) (fun b => v.OldSlow f b ∧ H ≤ v.m b) :=
    ((hs.lift hf hr).weaken (by omega)).mono (fun _ hx => ⟨hx.1,hx.2.1⟩)
  obtain ⟨L,hL,hpool,hcap⟩ := hi.peak
    ((finite_pre v.inj v.n).subset (fun _ hx => hx.2)) (by omega)
  refine ⟨L,hL,hf,hg,hn,by omega,hcap,?_,?_,hd.outer hf,?_⟩
  · have hc : Many (32*v.P) (fun b => v.OldSlow f b ∧ L ≤ v.m b ∧ t ≤ v.p b) := by
      apply hpool.drop hpre (by omega)
      rintro b ⟨hb,hb'⟩ hbad
      exact ⟨hb,hb',le_of_not_gt (fun he => hbad ⟨hb,by omega,he⟩)⟩
    obtain ⟨r,h⟩ := hc.slice (m := v.P) (by omega) hp
    exact ⟨r,h.mono (fun _ hx => ⟨hx.1.1,hx.1.2.1,hx.1.2.2,hx.2⟩)⟩
  · exact he.mono (fun _ hx => ⟨hL.trans hx.1,hx.2⟩)
  · intro r hr
    have hh : Many (61000*v.P) (fun b => v.OldSlow f b ∧ H ≤ v.m b ∧
        Angle f g b ∧ b%32 = r%32 ∧ v.m b ≤ L) := by
      apply (hs.lift hf hr).drop hcap (by omega)
      rintro b ⟨hb,hb',ha,he⟩ hbad
      exact ⟨hb,hb',ha,he,le_of_not_gt (fun h => hbad ⟨hb,h⟩)⟩
    apply hh.drop hpre (by omega)
    rintro b ⟨hb,hb',ha,he,hm⟩ hbad
    exact ⟨⟨ha,hb.2,le_of_not_gt (fun h => hbad ⟨hb,by omega,h⟩),by omega,by omega,hm⟩,he⟩

theorem start (v : Scene) (hn : v.Net t T 32) (hr : v.Rich H 4)
    (hH : 3*T < H) (ht : v.Late t H) :
    ∃ f g L D, v.Gear f g t T L D := by
  obtain ⟨f,hf⟩ := v.fast
  let U := v.down (1-f)
  obtain ⟨g,hg⟩ := U.fast
  obtain ⟨Y,hY,hd⟩ := peak_of_rich hg (hr.down (1-f))
  obtain ⟨r,hc⟩ := hd.late (ht.down (1-f)) hY
  have hs := stock hg (hn.down (1-f)) (by decide : (2:ℤ) ∣ 16) (by decide)
    (hc.weaken (by omega)) hd.cap' (by omega)
  have he : (v.down f).Late t (2*Y-T) :=
    (ht.down f).mono (by rintro x ⟨hx,hp⟩; exact ⟨by omega,hp⟩)
  have hu : Few (132*v.P) (fun x => v.OldSlow f x ∧ Y < v.m x ∧ v.p x < t) :=
    fun h => ht ((h.weaken (by omega)).mono (fun _ hx => ⟨hY.trans hx.2.1.le,hx.2.2⟩))
  obtain ⟨L,_,h⟩ := assemble hf hg hn hd hs (by omega) (by omega) he hu
  exact ⟨_,_,_,_,h⟩

end Erdos195.Torrent.Scene
