import Erdos195.DeepChamber

/-! # A late cohort reflects a whole population beyond the return bound -/

namespace Erdos195.Torrent

open Finset

theorem Box.left {R : ℤ → ℤ → Prop} {k : ℕ} {u : ℤ → ℤ} (hu : Function.Injective u)
    (h : Box k (fun x y => R (u x) y)) : Box k R := by
  obtain ⟨A,B,hA,hB,he⟩ := h
  refine ⟨A.image u,B,by rwa [card_image_of_injective A hu],hB,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact he x hx

namespace Scene

variable {v : Scene} {f g x b : ℤ} {t T L D s : ℕ} {X B Q : ℤ → Prop}

theorem Gear.returning (E : v.Gear f g t T L D) (hx : (v.down f).p x < v.p b)
    (hm : 2*L < (v.down f).m x) (hb : v.Post f g t T L D b)
    (he : ¬ Edge v.p v.n v.m f false (2*x+f) b)
    (hd : ¬ (v.OldSlow f (3*b-2*(2*x+f)) ∧ L < v.m (3*b-2*(2*x+f)))) :
    (v.down f).p (b-x-f) < v.p b ∧ (v.down f).m x ≤ (v.down f).m (b-x-f)+2*L := by
  have := E.fast.bit
  have hh := hb.bounded
  have hs := hb.angle.1
  change 2*L < v.m (2*x+f) at hm
  rcases resolve (by change 2*v.m b < v.m (2*x+f); omega) (by omega) hs hx hb.old he with hc|hc
  · have := v.third (2*x+f) b
    change v.p (2*(b-x-f)+f) < _ ∧ v.m (2*x+f) ≤ v.m (2*(b-x-f)+f)+2*L
    rw [show 2*(b-x-f)+f = 2*b-(2*x+f) by omega]
    exact ⟨hc,by omega⟩
  · have := v.fourth (2*x+f) b
    exact False.elim (hd ⟨⟨by omega,hc⟩,by omega⟩)

/-- One seed sends many distinct mirrors through centres in B. -/
theorem Gear.rebound (E : v.Gear f g t T L D) (hx : Many v.P X)
    (hX : ∀ x, X x → (v.down f).p x < s ∧ 2*L < (v.down f).m x)
    (hb : Many (4096*v.P) B) (hB : ∀ b, B b → v.Post f g t T L D b ∧ s ≤ v.p b)
    (hQ : ∀ x b, X x → B b → (v.down f).p (b-x-f) < v.p b →
      (v.down f).m x ≤ (v.down f).m (b-x-f)+2*L → Q (b-x-f)) :
    Many (1500*v.P) Q := by
  let R (b x : ℤ) := Edge v.p v.n v.m f false (2*x+f) b
  have hm : ¬ Box v.k R := fun h =>
    E.fast.clear false (Box.left (u := fun x => 2*x+f)
      (by intro x y he; dsimp at he; omega) h.flip)
  obtain ⟨x,hx,hb⟩ := clear hm (P := v.P) le_rfl hb hx (by omega) (m := 2048*v.P) (by omega)
  obtain ⟨hx',hg⟩ := hX x hx
  have hf := E.cap.preimage (fun b => 3*b-2*(2*x+f)) (by intro x y he; dsimp at he; omega)
  have hc : Many (1500*v.P) (fun b => Q (b-x-f)) := by
    apply hb.drop hf (by omega)
    rintro b ⟨hb,he⟩ hd
    obtain ⟨hpost,hl⟩ := hB b hb
    obtain ⟨h₁,h₂⟩ := E.returning (hx'.trans_le hl) hg hpost he hd
    exact hQ x b hx hb h₁ h₂
  exact hc.map (fun b => b-x-f) (by intro x y _ _ he; omega) (fun _ hx => hx)

end Scene
end Erdos195.Torrent
