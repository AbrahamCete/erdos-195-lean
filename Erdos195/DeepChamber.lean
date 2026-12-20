import Erdos195.MeshLift

/-! # Three amplifications below the slow quantile -/

namespace Erdos195.Torrent.Scene

variable {v : Scene} {f g i j r : ℤ} {t T L D s u Y : ℕ}

theorem Rich.sample (h : v.Rich Y 1) : Many (1024*v.P) (v.High Y) :=
  (h 0).mono (fun _ hx => hx.1)

theorem high_up (h : Many (1024*(v.down f).P) ((v.down f).High Y)) :
    Many (1024*v.P) (v.High Y) :=
  h.map (fun x => 2*x+f) (by intro x y _ _ he; omega) (fun _ hx => hx)

theorem Gear.deep (E : v.Gear f g t T L D) (_hi : (v.down f).Fast i)
    (hj : ((v.down f).down (1-i)).Fast j) :
    ∃ Y, 4*L+3*T < Y ∧ ((v.down f).down (1-i)).Peak j Y := by
  let W := v.down f
  let V := W.down (1-i)
  let Z := V.down (1-j)
  have := E.big
  obtain ⟨r,hc⟩ := E.core
  have hh : W.Rich (2*L-T) 16 :=
    (stock E.fast E.net (by decide) (by decide) hc E.cap (by omega)).rich E.fast
  have hr : Z.Rich (2*L-T) 4 := (hh.down (1-i)).down (1-j)
  have hn : Z.Net t T 4 := ((E.net.down f).down (1-i)).down (1-j)
  have he : Z.Late t L := (E.early.down (1-i)).down (1-j)
  obtain ⟨a,h₁⟩ := gain (q := 2) hn hr he (by omega) (by omega) (by decide)
  obtain ⟨b,h₂⟩ := gain (q := 1) (hn.down a) h₁ (he.down a) (by omega) (by omega) (by decide)
  have hm : Many (1024*Z.P) (Z.High (2*(2*(2*L-T)-T)-T)) := high_up (high_up h₂.sample)
  have hp : Many (128*V.P) (fun x =>
      V.OldSlow j x ∧ 2*(2*(2*L-T)-T)-T ≤ V.m x) := by
    have := hj.bit
    apply (hm.weaken (m := 128*V.P) (by change 128*V.P ≤ 1024*V.P; omega)).map
      (fun x => 2*x+(1-j)) (by intro x y _ _ he; omega)
    exact fun _ hx => ⟨⟨by omega,hx.1⟩,hx.2⟩
  obtain ⟨Y,hY,hc,hcap⟩ := hp.peak
    ((finite_pre V.inj V.n).subset (fun _ hx => hx.2)) (by have := V.pos; omega)
  exact ⟨Y,by omega,hc,hcap⟩

/-- W is the fast child, V is slow in W. The old peak in V controls
where mirrors of early W-points can land. -/
structure Chamber (v : Scene) (f g i j : ℤ) (t T L D s u Y : ℕ) (r : ℤ) : Prop where
  E : v.Gear f g t T L D
  slots : v.Slots f g t T L D s u r
  hi : (v.down f).Fast i
  hj : ((v.down f).down (1-i)).Fast j
  deep : 4*L+3*T < Y
  peak : ((v.down f).down (1-i)).Peak j Y

theorem Gear.chamber (E : v.Gear f g t T L D) :
    ∃ i j s u Y r, v.Chamber f g i j t T L D s u Y r := by
  obtain ⟨i,hi⟩ := (v.down f).fast
  obtain ⟨j,hj⟩ := ((v.down f).down (1-i)).fast
  obtain ⟨Y,hY,hd⟩ := E.deep hi hj
  obtain ⟨s,u,r,hq⟩ := E.slots
  exact ⟨i,j,s,u,Y,r,E,hq,hi,hj,hY,hd⟩

end Erdos195.Torrent.Scene
