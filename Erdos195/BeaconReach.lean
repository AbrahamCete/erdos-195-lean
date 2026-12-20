import Erdos195.BeaconScreen

/-!
# Linear margins with finitely many turns per line

Only two levels of clean comparisons are tested in the input band.
The other levels may have up to `K` changes of phase per single line.
With `b = 64 (4K+1)` we still reach all gaps `G` with margin `b² G`.
-/

namespace Erdos195.Beacon
open Chord

variable {p : Ranking} {G b : ℤ} {K : ℕ}

private theorem choose_screen (h : Budget p K) (hg : 1 ≤ G) (hb : 64*(4*(K:ℤ)+1) ≤ b)
    (ih : ∀ q z, 1 ≤ z → z < G → Budget q K → Reach q b z)
    (a : ℤ) (f : Flat p a (a+b*b*G) 2) :
    ∃ c : ℤ, a+G ≤ c ∧ c+G ≤ a+b*b*G ∧ Across p (c-4*G) (c+4*G) 1 G := by
  have hp : 64 ≤ b := by omega
  have hm := mul_le_mul_of_nonneg_right hp (by omega : 0 ≤ G)
  have he := mul_le_mul_of_nonneg_right hb (show 0 ≤ b*G by nlinarith)
  obtain ⟨l,hl,hu,hs⟩ := h.clear a (40*b*G) (by linarith)
  have ew : l+40*b*G ≤ a+b*b*G := by
    have := mul_nonneg (Int.natCast_nonneg K) (show 0 ≤ b*G by nlinarith)
    linarith
  let c := l+20*b*G
  refine ⟨c,by unfold c; linarith,by unfold c; linarith,screen h hg hp ?_ ih⟩
  refine ⟨clip f (by unfold c; linarith) (by unfold c; linarith),?_⟩
  rintro t ⟨ht,ht'⟩
  unfold c at *
  apply hs <;> linarith

private theorem fence {x y L U : ℤ} (h : Budget p K) (hg : 1 ≤ G)
    (f : Flat p L U 2) (l : Across p (L-4*G) (L+4*G) 1 G)
    (r : Across p (U-4*G) (U+4*G) 1 G)
    (hx : Band L U x) (hy : Band L U y) (ho : (y-x)%2=1)
    (hz : |y-x| ≤ G) (hf : Fast p 1 x) : p x < p y := by
  apply fill h.inj h.free f _ x y (y-x) hx hy (by ring) ho hz hf
  rintro a t ⟨ha,ha'⟩ ⟨ht,ht'⟩ he hw (hl|hu) h₁
  · have := abs_le.mp hw
    exact l _ _ (t-a) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by ring) he hw h₁
  · have := abs_le.mp hw
    exact r _ _ (t-a) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by ring) he hw h₁

theorem Budget.reach (h : Budget p K) (hg : 1 ≤ G) (hb : 64*(4*(K:ℤ)+1) ≤ b) :
    Reach p b G := by
  suffices hh : ∀ m : ℕ, ∀ G, 1 ≤ G → G ≤ (m:ℤ) → ∀ p, Budget p K → Reach p b G from
    hh G.toNat G hg (by omega) p h
  intro m
  induction m with
  | zero => intro G h₁ h₂; omega
  | succ m ih =>
    intro d hd hm q hq x y ho hz f hf
    have prev (r : Ranking) (z : ℤ) (h₁ : 1 ≤ z) (h₂ : z < d) :=
      ih z h₁ (by omega) r
    obtain ⟨L,hl,hl',left⟩ := choose_screen hq hd hb prev (x-b*b*d)
      (clip f le_rfl (by have := mul_nonneg (mul_self_nonneg b) (show 0 ≤ d by omega); omega))
    obtain ⟨U,hu,hu',right⟩ := choose_screen hq hd hb prev x
      (clip f (by have := mul_nonneg (mul_self_nonneg b) (show 0 ≤ d by omega); omega) le_rfl)
    have := abs_le.mp hz
    exact fence hq hd (clip f (by omega) (by omega)) left right ⟨by omega,by omega⟩
      ⟨by omega,by omega⟩ ho hz hf

end Erdos195.Beacon
