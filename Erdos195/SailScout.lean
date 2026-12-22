import Erdos195.SailGate

/-!
# Scouting a clear patch on just the selected parity
-/

namespace Erdos195.Sail
open Chord Tide Beacon

variable {w : Board} {c r b v G : ℤ}

private theorem scout (hp : Function.Injective w.p) (h4 : Guard w.p w.lo w.hi 2)
    (hg : 1 ≤ G) (hb : 64 ≤ b) (hs : 96*((((w.down r).starts 2).card:ℤ)+1) ≤ b)
    (hv : 1 ≤ v) (h : Below w r b v G) (hr : 0 ≤ r ∧ r < 2)
    (a : ℤ) (ha : w.lo ≤ a) (ha' : a+b*(b*v)*G ≤ w.hi)
    (f : Flat w.p a (a+b*(b*v)*G) 2) :
    ∃ c : ℤ, a+G ≤ c ∧ c+G ≤ a+b*(b*v)*G ∧ Across w.p (c-4*G) (c+4*G) 1 G := by
  let E := ((w.down r).starts 2).image fun t => 2*t+r
  have he : 96*((E.card:ℤ)+1) ≤ b := by
    have hc : E.card ≤ ((w.down r).starts 2).card := Finset.card_image_le
    omega
  have hvb : 64 ≤ b*v := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hvb (by omega : 0 ≤ G)
  have he' := mul_le_mul_of_nonneg_right he (show 0 ≤ (b*v)*G by linarith)
  obtain ⟨l,hl,hu,ho⟩ := Tide.clear E a (96*(b*v)*G) (by linarith)
  have ew : l+96*(b*v)*G ≤ a+b*(b*v)*G := by linarith
  let c := l+48*(b*v)*G
  have cl : a ≤ c-40*(b*v)*G := by unfold c;linarith
  have cu : c+40*(b*v)*G ≤ a+b*(b*v)*G := by unfold c;linarith
  refine ⟨c,by unfold c;linarith,by unfold c;linarith,
    gate hp h4 h hr hg (by omega) (ha.trans cl) (cu.trans ha') ⟨clip f cl cu,?_⟩⟩
  rintro t ⟨ht,ht'⟩ hw
  apply ho (2*t+r) (by unfold c at ht;linarith) (by unfold c at ht';linarith)
  exact Finset.mem_image.mpr ⟨t,(Board.mem ..).mpr
    ⟨(w.band ..).mpr ⟨by omega,by omega⟩,hw⟩,rfl⟩

/-- Only one prescribed child is charged or queried. -/
theorem step (hp : Function.Injective w.p) (h4 : Guard w.p w.lo w.hi 2)
    (hg : 1 ≤ G) (hb : 64 ≤ b) (hs : 96*((((w.down r).starts 2).card:ℤ)+1) ≤ b)
    (hv : 1 ≤ v) (h : Below w r b v G) (hr : 0 ≤ r ∧ r < 2) : Cross w b v G := by
  intro x y ho hz hx hx' f hf
  have hbp : 0 < b := by omega
  have hn : 0 ≤ b*(b*v)*G := by positivity
  obtain ⟨L,hl,hl',left⟩ := scout hp h4 hg hb hs hv h hr (x-b*(b*v)*G)
    hx (by omega) (clip f le_rfl (by omega))
  obtain ⟨U,hu,hu',right⟩ := scout hp h4 hg hb hs hv h hr x
    (by omega) hx' (clip f (by omega) le_rfl)
  have := abs_le.mp hz
  exact Tide.fence hp (h4.restrict (by omega) (by omega) le_rfl) hg
    (clip f (by omega) (by omega)) left right ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ho hz hf

end Erdos195.Sail
