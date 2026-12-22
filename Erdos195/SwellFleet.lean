import Erdos195.SwellBank
import Erdos195.ShoalPair

/-! # A single bounded odd factor on every lattice -/

namespace Erdos195.Swell
open Shoal Finset

variable {Γ : ℕ → ℕ} {b h J : ℕ} {E : ℝ} {p : Ranking}

theorem Office.crowd (v : Office Γ b h E) (hs : Slow Γ J)
    (hp : Function.Injective p) (h4 : FourFree p) :
    ∃ z ∈ factors (h+100), Crowd p Γ gear z := by
  have hh := cover_crowd (J := 0) (h := h+100) hs gentle.1
    (p := p) (fun east west => v.breakdown hp h4 east west)
  rwa [show aperture 0 gear = gear by funext i;simp [aperture]] at hh

theorem Office.odd (v : Office Γ b h E) (hs : Slow Γ J)
    (hp : Function.Injective p) (h4 : FourFree p) :
    ∃ z : ℤ, |z| ≤ 2^(h+100) ∧ z%2 = 1 ∧ Crowd p Γ gear z := by
  obtain ⟨y,hy,ht⟩ := v.crowd hs hp h4
  obtain ⟨hne,hb⟩ := mem_erase.mp hy
  obtain ⟨z,hz,ho,hh⟩ := ht.odd gentle v.weight hne
  exact ⟨z,hz.trans (abs_le.mpr (mem_Icc.mp hb)),ho,hh⟩

theorem Office.uniform (v : Office Γ b h E) (hs : Slow Γ J) :
    Uniform Γ gear (2^(h+100)) := by
  intro p hp h4 r d hd
  obtain ⟨z,hz,ho,ht⟩ := v.odd hs (affine_inj hp r hd.ne') (affine_fourFree h4 r d)
  exact ⟨z,hz,ho,ht.fleet hp hd gentle⟩

theorem supply {K : ℕ} (hk : 0 < K) :
    ∃ C : ℤ, 0 < C ∧ ∃ R J : ℕ, 2 ≤ R ∧ Slow (dial R J K) J ∧
      Uniform (dial R J K) gear C := by
  obtain ⟨J,Y,R,hr,hs,w⟩ := log_schedule hk
  obtain ⟨b,h,⟨v⟩⟩ := w.mint
  obtain ⟨b',E,v'⟩ := office v
  exact ⟨_,by positivity,R,J,hr,hs,v'.uniform hs⟩

end Erdos195.Swell
