import Erdos195.BranchFuel

/-! # A grid priced by its absolute resolution and conditional defect mass -/

namespace Erdos195.Branch
open Beacon Chord Surge

structure Grid (M : Budget) (k : ℕ) where
  p : Ranking
  r : ℤ
  rich : 10^26 ≤ M.scale
  w : Weight
  east : Grant p M w
  west : Grant (rev p) M (reverse w)

variable {M : Budget} {k i : ℕ}

namespace Grid
variable (v : Grid M k)

def u (x : ℤ) := 2^k*x+v.r
def q := zoom v.p k v.r
def down (j : ℤ) : Grid M (k+1) := ⟨v.p,v.u j,v.rich,v.w,v.east,v.west⟩
def flip : Grid M k := ⟨rev v.p,-v.r,v.rich,reverse v.w,v.west,by
  rw [show rev (rev v.p) = v.p by funext x;simp [rev],
    show reverse (reverse v.w) = v.w by funext k r;simp [reverse]]
  exact v.east⟩

def tax : ℝ := v.w k v.r
def Live (d : ℕ) := v.tax * 2^(k+d) ≤ 1

theorem tax_nonneg : 0 ≤ v.tax := v.east.nonneg _ _

theorem tax_split (hs : Split v.w) (j : ℤ) : (v.down j).tax + (v.down (1-j)).tax ≤ v.tax :=
  hs k v.r j

theorem tax_flip : v.flip.tax = v.tax := by simp [tax,flip,reverse]

variable {v}
theorem Live.trim {d e : ℕ} (h : v.Live d) (he : e ≤ d) : v.Live e :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.add_le_add_left he k)) v.tax_nonneg).trans h

theorem Live.down {d : ℕ} (h : v.Live (d+1)) (j : ℤ) : (v.down j).Live d := by
  have he : (v.down j).tax ≤ v.tax := v.east.bound k v.r j
  unfold Live
  rw [show k+1+d=k+(d+1) by omega]
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans h

theorem Live.flip {d : ℕ} (h : v.Live d) : v.flip.Live d := by
  unfold Live;rw [tax_flip];exact h

theorem Live.chart {d : ℕ} (h : v.Live d) : Ready v.q :=
  v.east.chart k v.r (h.trim (Nat.zero_le _))

theorem Live.phase {d : ℕ} (h : v.Live d) : ∃ j, Phase v.q j := h.chart.phase

variable (v)
theorem step : (1:ℤ) ≤ 2^k := one_le_pow₀ (by decide)
include v in
theorem pos : 0 < M.scale := lt_of_lt_of_le (by decide) v.rich
include v in
theorem enough : 10^26 * (2:ℤ)^k ≤ fee M k :=
  (mul_le_mul_of_nonneg_right v.rich (by positivity)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) v.pos.le)
theorem inj : Function.Injective v.q := zoom_inj v.east.inj _ _
theorem free : FourFree v.q := affine_free v.east.free _ _
theorem guard (x : ℤ) : Flare.Guard v.q x := fun b _ => v.free x b

theorem add (x z : ℤ) : v.u (x+z) = v.u x+2^k*z := by unfold u;ring
theorem sub (x z : ℤ) : v.u (x-z) = v.u x-2^k*z := by unfold u;ring
theorem diff (x y : ℤ) : 2^k*(y-x) = v.u y-v.u x := by unfold u;ring
theorem strict : StrictMono v.u := fun a b h =>
  add_lt_add_left (mul_lt_mul_of_pos_left h (by positivity)) _
theorem mono : Monotone v.u := v.strict.monotone
theorem echo (x y : ℤ) : v.u (2*y-x) = 2*v.u y-v.u x := by unfold u;ring
theorem fourth (x y : ℤ) : v.u (3*y-2*x) = 3*v.u y-2*v.u x := by unfold u;ring

theorem down_u (j x : ℤ) : (v.down j).u x = v.u (2*x+j) := by
  simp only [u,down,pow_succ];ring
theorem down_q (j x : ℤ) : (v.down j).q x = v.q (2*x+j) := by
  change v.p ((v.down j).u x) = _
  rw [down_u];rfl
theorem flip_u (x : ℤ) : v.flip.u x = -v.u (-x) := by
  simp only [flip,u];ring
theorem flip_q (x : ℤ) : v.flip.q x = v.q (-x) := by
  unfold q zoom; simp only [flip,rev];congr 1;ring

theorem opposed {j : ℤ} {d : ℕ} (lv : v.Live d) (hj : Phase v.q j) :
    Phase v.flip.q (1-j) := by
  rw [show v.flip.q = rev v.q from funext v.flip_q]
  exact lv.chart.opposed hj

end Grid
end Erdos195.Branch
