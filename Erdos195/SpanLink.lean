import Erdos195.SpanGlide
import Erdos195.FlarePort

/-! # A comparison bridge of length M·L from a row budget L

An empty first row need not propagate lane by lane. It suffices to
retain a single late lane in the last row, which can enter the target.
-/

namespace Erdos195.Span
open Direction

variable {p : Ranking} {O H x y q g m L : ℤ}

theorem link (hi : Function.Injective p) (h4 : Protected p O)
    (w : Corridor (fun x y => p x < p y) O H) (ho : O ≤ x) (hq : 0 < q)
    (hb : 64*(q*m) ≤ H) (hw : Dy m) (hk : Fare m L) (hl : x+4*H < y)
    (hd : y-x ≤ m*L) (r : ℤ)
    (hs : ∀ z, x < z → z ≤ x+2*H → q ∣ z-r → p x < p z)
    (ht : ∀ z, y-2*H ≤ z → z < y → q ∣ z-r → p z < p y) : p x < p y := by
  let D := q*m
  have hm := hw.pos
  have hp : 0 < D := mul_pos hq hm
  have hh : D ≤ H := by unfold D at *;omega
  have hq' := le_mul_of_one_le_right hq.le (show 1 ≤ m by omega)
  let a := x+1+(r-(x+1))%q
  have ha : x < a ∧ a ≤ x+q := by
    have := Int.emod_nonneg (r-(x+1)) hq.ne'
    have := Int.emod_lt_of_pos (r-(x+1)) hq
    unfold a; omega
  have he (i : ℤ) : q ∣ a+q*i-r := by
    refine ⟨i-(r-(x+1))/q,?_⟩
    have := Int.emod_add_mul_ediv (r-(x+1)) q
    rw [mul_sub]; unfold a; omega
  let n := (y-D-a)/D
  have hn : 0 ≤ n := Int.ediv_nonneg (by unfold D at *;omega) hp.le
  have hn' : n ≤ L := by
    have hv := le_mul_of_one_le_left hm.le (show 1 ≤ q by omega)
    have hu := mul_le_mul_of_nonneg_right hv hk.nonneg
    apply le_of_lt
    apply (Int.ediv_lt_iff_lt_mul hp).mpr
    rw [mul_comm (L)]
    unfold D;omega
  have fit (i : ℤ) (hi : 0 ≤ i) (hi' : i < m) : 0 ≤ q*i ∧ q*i < D :=
    ⟨mul_nonneg hq.le hi,mul_lt_mul_of_pos_left hi' hq⟩
  have hs' (i : ℤ) (hi : 0 ≤ i) (hi' : i < m) : p x < p (a+q*i) := by
    have := fit i hi hi'
    exact hs _ (by omega) (by omega) (he _)
  obtain ⟨i,h₁,h₂,h₃⟩ := conveyor hi h4 w (show O ≤ a by omega) hq hb hw hn hk hn' x hs'
  have hu : n*D ≤ y-D-a := Int.ediv_mul_le _ hp.ne'
  have hd' : y-D-a < (n+1)*D :=
    (Int.ediv_lt_iff_lt_mul hp).mp (by unfold n;omega)
  rw [add_mul,one_mul] at hd'
  have := fit i h₁ h₂
  change p x < p (a+n*D+q*i) at h₃
  refine lt_trans h₃ (ht _ (by omega) (by omega) ?_)
  rw [show a+n*D+q*i = a+q*(n*m+i) by unfold D; ring]
  exact he _

theorem arriving (hinj : Function.Injective p) (h4 : Protected p O)
    (w : Corridor (fun x y => p x < p y) O H) (ho : O ≤ x) (hxy : x < y)
    (hd : y-x ≤ m*L) (hp : x%2 ≠ y%2)
    (hg : 0 < g) (he : g%2 = 0) (hb : 64*(2*g*m) ≤ H) (hw : Dy m) (hk : Fare m L)
    (hi : p x < p (x+1)) (hj : p (y-g) < p y) : p x < p y := by
  have := le_mul_of_one_le_right (by omega : 0 ≤ 2*g) (show 1 ≤ m from hw.pos)
  have hc : Flare.Connect p x y H (2*g) (y-g) :=
    fun hl => link hinj h4 w ho (by omega) hb hw hk hl hd _
  exact hc.arriving w ho hxy hp hg he (by omega) hi hj

theorem leaving (hinj : Function.Injective p) (h4 : Protected p O)
    (w : Corridor (fun x y => p x < p y) O H) (ho : O ≤ x) (hxy : x < y)
    (hd : y-x ≤ m*L) (hp : x%2 ≠ y%2)
    (hg : 0 < g) (he : g%2 = 0) (hb : 64*(2*g*m) ≤ H) (hw : Dy m) (hk : Fare m L)
    (hi : p x < p (x+g)) (hj : p (y-1) < p y) : p x < p y := by
  have := le_mul_of_one_le_right (by omega : 0 ≤ 2*g) (show 1 ≤ m from hw.pos)
  have hc : Flare.Connect p x y H (2*g) (x+g) :=
    fun hl => link hinj h4 w ho (by omega) hb hw hk hl hd _
  exact hc.leaving w ho hxy hp hg he (by omega) hi hj

end Erdos195.Span
