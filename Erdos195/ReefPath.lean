import Erdos195.ReefPrefix

/-! # Infinitely many turns on one guided 2-adic path -/

namespace Erdos195.Reef
open Filter

variable {N : ℕ} {a : Rule N} {ρ : ℕ → ℕ} {p : Ranking} {r d : ℤ}

namespace Prefix

theorem Ext.trans {u v w : Prefix a ρ} (h : u.Ext v) (g : v.Ext w) : u.Ext w := by
  refine ⟨h.1.trans g.1,?_⟩
  rw [show w.col-u.col=(w.col-v.col)+(v.col-u.col) by ring]
  exact dvd_add ((pow_dvd_pow _ (Nat.mul_le_mul_left N h.1)).trans g.2) h.2

theorem chain (a : Rule N) (hm : Monotone ρ) (hu : Tendsto ρ atTop atTop)
    (hp : Function.Injective p) (h4 : FourFree p) (hd : 0 < d) (r : ℤ) :
    ∃ V : ℕ → Prefix a ρ, (∀ i, i ≤ (V i).len) ∧ (∀ i j, i ≤ j → (V i).Ext (V j)) ∧
      ∀ i, (V i).Link p r d (V (i+1)) := by
  choose f hf using fun v : Prefix a ρ => v.advance (r := r) hm hu hp h4 hd
  let V : ℕ → Prefix a ρ := Nat.rec (root a ρ) fun _ v => f v
  have he (i : ℕ) : (V i).Link p r d (V (i+1)) := hf (V i)
  refine ⟨V,?_,?_,he⟩
  · intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (he i).2.1)
  intro i j h
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl,by simp⟩
  | succ j _ ih => exact ih.trans (he j).1

end Prefix

/-- Finite-prefix description of a 2-adic path. Values need not be
least nonnegative representatives. -/
def Path (Y : ℕ → ℤ) := ∀ i j : ℕ, i ≤ j → (2:ℤ)^i ∣ Y j-Y i

def Follows (a : Rule N) (ρ : ℕ → ℕ) (Y : ℕ → ℤ) :=
  Path Y ∧ ∀ i, a.misses i (Y (N*i)) ≤ ρ i

def Recurs (p : Ranking) (N : ℕ) (r d z : ℤ) (Y : ℕ → ℤ) :=
  ∀ J T : ℕ, ∃ j y, J ≤ j ∧ (2:ℤ)^j ∣ y-Y j ∧ Hit p N r d z T j y

/-- The exception allowance may tend to infinity arbitrarily slowly.
One signed odd factor and one path work for all future cuts. -/
theorem path (a : Rule N) (hm : Monotone ρ) (hu : Tendsto ρ atTop atTop)
    (hp : Function.Injective p) (h4 : FourFree p) (r d : ℤ) (hd : 0 < d) :
    ∃ (Y : ℕ → ℤ) (z : ℤ), Follows a ρ Y ∧ |z| ≤ alphabet N ∧ z%2=1 ∧
      Recurs p N r d z Y := by
  obtain ⟨V,hl,he,hf⟩ := Prefix.chain a hm hu hp h4 hd r
  let Y := fun i => (V i).col
  have hn : 0 < N := by have := a.size;omega
  have hb (i : ℕ) : i ≤ N*(V i).len := (hl i).trans (Nat.le_mul_of_pos_left _ hn)
  have hc : Follows a ρ Y :=
    ⟨fun i j h => (pow_dvd_pow _ (hb i)).trans (he i j h).2,
     fun i => (V (N*i)).valid i ((Nat.le_mul_of_pos_left _ hn).trans (hl _))⟩
  have hh (i : ℕ) : ∃ z, |z| ≤ alphabet N ∧ z%2=1 ∧
      ∃ j y, i ≤ j ∧ (2:ℤ)^j ∣ y-Y j ∧ Hit p N r d z i j y := by
    obtain ⟨j,z,hj,hu',hz,ho,hw⟩ := (hf i).2.2
    have hh := (hb i).trans_lt hj
    have hg := (pow_dvd_pow _ hu'.le).trans (he (i+1) j hh).2
    exact ⟨z,hz,ho,j,(V (i+1)).col,hh.le,by rw [←neg_sub];exact dvd_neg.mpr hg,
      hw.earlier (hl i)⟩
  obtain ⟨z,hz,ho,hw⟩ := color hh
  refine ⟨Y,z,hc,hz,ho,fun J T => ?_⟩
  obtain ⟨i,hi,j,y,hj,hc',hv⟩ := frequently_atTop.mp hw (max J T)
  exact ⟨j,y,by omega,hc',hv.earlier (by omega)⟩

end Erdos195.Reef
