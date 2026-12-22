import Erdos195.ShoalCrowd
import Erdos195.RillLattice

/-! # Removing the powers of two from the fixed factor -/

namespace Erdos195.Shoal
open Finset Tide

def Gentle (V : ℕ → ℕ) :=
  (∀ i, 1 ≤ V i) ∧ ∀ m, ∃ E : ℕ, ∀ i, V (i+m) ≤ E*V i

variable {J Q R b h : ℕ} {u V F Γ : ℕ → ℕ} {p : Ranking} {z : ℤ}

theorem Road.gentle (w : Road J Q R u F Γ) : Gentle (aperture J F) := by
  refine ⟨fun _ => w.pos _,?_⟩
  intro m
  refine ⟨Q^m,fun i => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hl : (i+(m+1))/(J+1) ≤ (i+m)/(J+1)+1 := by
      rw [← Nat.add_div_right (i+m) (show 0<J+1 by omega)]
      exact Nat.div_le_div_right (by omega)
    rw [pow_succ',mul_assoc]
    exact ((w.bigger hl).trans (w.ratio _)).trans (Nat.mul_le_mul_left _ ih)

theorem Crowd.odd (t : Crowd p Γ V z) (hg : Gentle V)
    (hw : Monotone Γ) (hz : z ≠ 0) : ∃ y : ℤ, |y| ≤ |z| ∧ y%2=1 ∧ Crowd p Γ V y := by
  have hh : Inward.ThinStep |z| z := ⟨0,z,le_rfl,by simp⟩
  obtain ⟨y,hy,ho,m,he⟩ := hh.odd hz
  obtain ⟨D,hD⟩ := hg.2 m
  refine ⟨y,hy,ho,?_⟩
  intro L
  apply (t (L*D)).lift (m := m) (fun j => hw (by omega))
  intro j
  apply sites_map id
  · intro x x' h
    exact (pow_dvd_pow _ (show j ≤ j+m by omega)).trans h
  rintro x ⟨hp,hc,hd⟩
  change core p V y L (j+m) x
  have eq : y*2^(j+m)=z*2^j := by rw [he,pow_add];ring
  have hi : x*z=x*y*2^m := by rw [he];ring
  unfold core;rw [eq]
  rw [hi] at hp
  refine ⟨pos_of_mul_pos_left hp (by positivity),le_trans ?_ hc,hd⟩
  have hv : (V (j+m):ℤ) ≤ D*(V j:ℤ) := by exact_mod_cast hD j
  rw [Nat.cast_mul,mul_assoc (L:ℤ) D]
  gcongr

theorem Mint.odd (v : Mint J Q R b h u F Γ) (hs : Slow Γ J)
    (hp : Function.Injective p) (h4 : FourFree p) :
    ∃ z : ℤ, |z| ≤ 2^h ∧ z%2 = 1 ∧ Crowd p Γ (aperture J F) z := by
  obtain ⟨y,hy,ht⟩ := v.crowd hs hp h4
  obtain ⟨hne,hb⟩ := mem_erase.mp hy
  obtain ⟨z,hz,ho,hh⟩ := ht.odd v.road.gentle hs.mono hne
  exact ⟨z,hz.trans (abs_le.mpr (mem_Icc.mp hb)),ho,hh⟩

end Erdos195.Shoal
