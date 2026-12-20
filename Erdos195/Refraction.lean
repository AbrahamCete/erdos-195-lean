import Erdos195.Scene

/-! # Turning a robust upper quantile into a large population of images -/

namespace Erdos195.Torrent.Scene

variable {v : Scene} {f g a b q r : ℤ} {t T L H : ℕ}

def Stock (v : Scene) (f : ℤ) (H : ℕ) (q : ℤ) := ∀ r : ℤ, r%2 = f →
  Many (62000*v.P) (fun x => v.High H x ∧ x%q = r%q)

theorem stock (hf : v.Fast f) (hn : v.Net t T q) (h₂ : 2 ∣ q) (hq : q ∣ 32)
    (hc : Many v.P (v.Core f t L r))
    (hcap : Few (512*v.P) (fun x => v.OldSlow f x ∧ L < v.m x)) (hL : 2*T < L) :
    v.Stock f (2*L-T) q := by
  intro u hu
  obtain ⟨b,hb,hA⟩ := Torrent.clear (P := v.P) (hf.clear true) le_rfl (hn (2*r-u)) hc
    le_rfl (m := 63000*v.P) (by omega)
  have he : b ≡ r [ZMOD q] := Int.ModEq.of_dvd hq hb.2.2.2
  have ha : Many (62000*v.P) (fun a =>
      v.Low t T a ∧ a%q = (2*r-u)%q ∧ v.p (2*b-a) < v.p b) := by
    apply hA.drop (hcap.preimage (fun a => 3*b-2*a)
      (by intro x y he; dsimp at he; omega)) (by omega)
    rintro a ⟨⟨ha,hq'⟩,hclear⟩ hd
    refine ⟨ha,hq',?_⟩
    have := Int.ModEq.of_dvd h₂ hq'
    change a%2 = (2*r-u)%2 at this
    obtain ⟨hbt,hbm,hbl,_⟩ := hb
    obtain ⟨hat,ham⟩ := ha
    rcases resolve (by change 2*v.m a < v.m b; omega) (by omega) hbt.1
      (hat.trans_le hbl) hbt.2 hclear with hh|hh
    · exact hh
    · have := v.fourth a b
      exact False.elim (hd ⟨⟨by have := hbt.1; omega,hh⟩,by omega⟩)
  apply ha.map (fun a => 2*b-a) (by intro x y _ _ he; omega)
  intro a ha'
  have hu' := (he.mul_left 2).sub ha'.2.1
  rw [show 2*r-(2*r-u) = u by omega] at hu'
  refine ⟨⟨ha'.2.2.trans hb.1.2,?_⟩,hu'⟩
  have := v.third a b
  have := ha'.1.2
  have := hb.2.1
  omega

theorem Peak.cap' (h : v.Peak f L) :
    Few (512*v.P) (fun x => v.OldSlow f x ∧ L < v.m x) :=
  fun h' => h.cap (h'.weaken (by omega))

theorem Stock.weaker {l : ℕ} (h : v.Stock f H q) (hl : l ≤ H) : v.Stock f l q := by
  intro r hr
  exact (h _ hr).mono (fun x hx => ⟨⟨hx.1.1,hl.trans hx.1.2⟩,hx.2⟩)

theorem Stock.rich (h : v.Stock f H (2*q)) (hf : v.Fast f) : (v.down f).Rich H q := by
  intro r
  have := hf.bit
  have hs := h (2*r+f) (by omega)
  exact (hs.pull).weaken (by change 1024*v.P ≤ 62000*v.P; omega)

theorem gain (hn : v.Net t T (2*q)) (hh : v.Rich H (2*q)) (ht : v.Late t L)
    (h₁ : 2*T < H) (h₂ : L ≤ H) (hq : 2*q ∣ 32) :
    ∃ f, (v.down f).Rich (2*H-T) q := by
  obtain ⟨f,hf⟩ := v.fast
  have h2 : (2:ℤ) ∣ 2*q := dvd_mul_right _ _
  have hr : v.Rich H 2 := by
    intro r
    exact (hh r).mono (fun _ hx => ⟨hx.1,Int.ModEq.of_dvd h2 hx.2⟩)
  obtain ⟨D,hD,hd⟩ := peak_of_rich hf hr
  obtain ⟨r,hc⟩ := hd.late ht (by omega)
  have hs := stock hf hn h2 hq (hc.weaken (by omega)) hd.cap' (by omega)
  exact ⟨f,(hs.weaker (l := 2*H-T) (by omega)).rich hf⟩

end Erdos195.Torrent.Scene
