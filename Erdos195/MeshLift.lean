import Erdos195.TimeSlots

/-!
# Lossless recovery of a thick low net

One of the two finer residue classes contains at least half the anchors.
Two disjoint pieces of the restricted difference set then restore the
original thickness, despite positive losses on both projections.
-/

namespace Erdos195.Torrent

variable {R : ℤ → ℤ → Prop} {S X Y Q : ℤ → Prop} {P k : ℕ}

theorem difference (hh : ¬ Box k R) (hp : quota k ≤ P) (hs : Few (128*P) S)
    (hx : Many (32768*P) X) (hy : Many (50000*P) Y)
    (h : ∀ x y, X x → Y y → ¬ R x y → ¬ S (3*y-2*x) → Q (2*y-x)) :
    Many (65536*P) Q := by
  have hp' := (quota_pos k).trans_le hp
  obtain ⟨x₀,hx₀,hx₁⟩ := hx.split (m := 31000*P) (by omega) hp'
  obtain ⟨y₀,hy₀,hy₁⟩ := hy.split (m := 48000*P) (by omega) hp'
  obtain ⟨b,hb,hA⟩ := clear hh hp hx₁ hy₀ (by omega) (m := 28000*P) (by omega)
  obtain ⟨a,ha,hB⟩ := clear (R := fun y x => R x y) (fun h => hh h.flip) hp hy₁ hx₀
    (by omega) (m := 45000*P) (by omega)
  have hlo : Many (27000*P) (fun z => Q z ∧ z < 2*y₀-x₀) := by
    have hu : Many (27000*P) (fun x => Q (2*b-x) ∧ 2*b-x < 2*y₀-x₀) := by
      apply hA.drop (hs.preimage (fun x => 3*b-2*x)
        (by intro x y he; dsimp at he; omega)) (by omega)
      exact fun x hx hd => ⟨h x b hx.1.1 hb.1 hx.2 hd,by omega⟩
    exact hu.map (fun x => 2*b-x) (by intro x y _ _ he; omega) (fun _ hx => hx)
  have hhi : Many (44000*P) (fun z => Q z ∧ 2*y₀-x₀ < z) := by
    have hu : Many (44000*P) (fun y => Q (2*y-a) ∧ 2*y₀-x₀ < 2*y-a) := by
      apply hB.drop (hs.preimage (fun y => 3*y-2*a)
        (by intro x y he; dsimp at he; omega)) (by omega)
      exact fun y hy hd => ⟨h a y ha.1 hy.1.1 hy.2 hd,by omega⟩
    exact hu.map (fun y => 2*y-a) (by intro x y _ _ he; omega) (fun _ hy => hy)
  exact (hlo.combine hhi (fun _ h₁ h₂ => h₁.2.not_ge h₂.2.le)
    (S := Q) (fun _ h => h.1) (fun _ h => h.1)).weaken (by omega)

namespace Scene

variable {v : Scene} {f g x y : ℤ} {t T L D s : ℕ}

theorem Gear.reflect (E : v.Gear f g t T L D)
    (ha : v.Low t T x) (hax : x%2 = f) (hb : v.Post f g t T L D y)
    (hs : v.p y < s) (h : ¬ Edge v.p v.n v.m f true x y)
    (hd : ¬ v.Outer f g D (3*y-2*x)) :
    v.Low s (2*L+T) (2*y-x) := by
  have hy := hb.angle
  have hh := hb.high
  have hl := hb.above
  have ht := hb.bounded
  obtain ⟨hx,hT⟩ := ha
  have := v.third x y
  rcases resolve (by change 2*v.m x < v.m y; omega) hax hy.1 (hx.trans_le hb.late)
    hb.old h with hc|hc
  · exact ⟨hc.trans hs,by omega⟩
  · have := v.fourth x y
    obtain ⟨hy,hy'⟩ := hy
    have hh : (3*y-2*x)/2 = y/2+(y-x) := by omega
    have := E.fast.bit
    exact False.elim (hd ⟨⟨by omega,hc⟩,by rw [hh]; omega,by omega⟩)

theorem Gear.lift (E : v.Gear f g t T L D) (he : v.Early f g t T L D s) :
    (v.down f).Net s (2*L+T) 32 := by
  intro r
  let β := 2*g+1-f
  let α := 2*β-(2*r+f)
  have hh : ∃ δ : ℤ, (δ = 0 ∨ δ = 1) ∧
      Many (32768*v.P) (fun a => v.Low t T a ∧ a%64 = (α+32*δ)%64) := by
    rcases (E.net α).either (k := 32768*v.P) (m := 32768*v.P) (by omega)
      (R := fun a => v.Low t T a ∧ a%64 = (α+32*0)%64)
      (S := fun a => v.Low t T a ∧ a%64 = (α+32*1)%64)
      (by
        rintro x ⟨hx,hx'⟩
        simp only [hx,true_and]
        obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hx'
        rcases show z = 2*(z/2) ∨ z = 2*(z/2)+1 by omega with hz'|hz'
        · exact .inl (Int.modEq_iff_dvd.mpr ⟨z/2,by omega⟩)
        · exact .inr (Int.modEq_iff_dvd.mpr ⟨z/2+1,by omega⟩)) with hh|hh
    · exact ⟨0,Or.inl rfl,hh⟩
    · exact ⟨1,Or.inr rfl,hh⟩
  obtain ⟨δ,hδ,hA⟩ := hh
  have ha : Angle f g (β+16*δ) := by
    have := E.fast.bit
    have := E.inner.bit
    unfold Angle β
    omega
  have hB := he _ ha
  have hout : Many (65536*v.P) (fun z => v.Low s (2*L+T) z ∧
      z%(2*32) = (2*r+f)%(2*32)) := by
    apply difference (E.fast.clear true) le_rfl E.guard hA hB
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb',hs⟩ hc hd
    have := E.fast.bit
    unfold α at ha'
    exact ⟨E.reflect ha (by omega) hb hs hc hd,by omega⟩
  exact hout.pull

end Scene
end Erdos195.Torrent
