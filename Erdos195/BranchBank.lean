import Erdos195.BranchMirror

/-! # Low and high residue nets at a single chronological cut -/

namespace Erdos195.Branch.Grid
open Beacon

variable {M : Budget} {T U H j a : ℤ} {k d n : ℕ} {v : Grid M k}

def Low (v : Grid M k) (n : ℕ) (T : ℤ) : Pile :=
  fun a => v.q a < n ∧ 1 ≤ v.u a ∧ v.u a ≤ T

def High (v : Grid M k) (n : ℕ) (H : ℤ) : Pile :=
  fun b => v.q b < n ∧ H ≤ v.u b

def Floor (v : Grid M k) (n : ℕ) (T : ℤ) : Prop :=
  ∀ a, v.q a < n → -T ≤ v.u a

structure Bank (v : Grid M k) (n : ℕ) (T : ℤ) (d : ℕ) : Prop where
  floor : Floor v n T
  low : Cover (v.Low n T) d

theorem Low.down {x : ℤ} : Low (v.down j) n T x ↔ Low v n T (2*x+j) := by
  simp only [Low,down_u,down_q]

theorem High.down {x : ℤ} : High (v.down j) n H x ↔ High v n H (2*x+j) := by
  simp only [High,down_u,down_q]

theorem Floor.down (h : Floor v n T) (j : ℤ) : Floor (v.down j) n T := by
  intro a ha
  rw [down_u]
  rw [down_q] at ha
  exact h _ ha

theorem Bank.more (h : Bank v n T d) (hu : T ≤ U) : Bank v n U d :=
  ⟨fun a ha => (neg_le_neg hu).trans (h.floor a ha),
   h.low.mono fun _ ha => ⟨ha.1,ha.2.1,ha.2.2.trans hu⟩⟩

theorem Bank.trim {e : ℕ} (h : Bank v n T d) (he : e ≤ d) : Bank v n T e :=
  ⟨h.floor,h.low.weaken he⟩

theorem Bank.down (h : Bank v n T (d+1)) (j : ℤ) : Bank (v.down j) n T d := by
  refine ⟨h.floor.down j,?_⟩
  have hc := (h.low.weaken (show 1+d ≤ d+1 by omega)).slice j
  exact hc.mono fun x hx => Low.down.mpr (by simpa only [slice,pow_one,add_comm] using hx)

theorem high_down (h : Cover (High v n H) (d+1)) (j : ℤ) :
    Cover (High (v.down j) n H) d := by
  have hc := (h.weaken (show 1+d ≤ d+1 by omega)).slice j
  exact hc.mono fun x hx => High.down.mpr (by simpa only [slice,pow_one,add_comm] using hx)

/-- On the opposite side the floor makes every low representative
a marker. Only two residue classes have to be represented. -/
theorem Bank.dark (h : Bank v n T 1) (lv : v.Live 0) (hj : Phase v.q j) (hf : fee M k ≤ T) :
    Signal v.flip (8*T) (1-j) := by
  obtain ⟨z,hz⟩ := h.low (1-j)
  let a := 1-j+2^1*z
  change v.Low n T a at hz
  have ha := hz.1
  have hu := hz.2
  have := hj.bit
  refine activate lv.flip (v.opposed lv hj) hf (a := -a) ?_ (by unfold a;norm_num;omega)
  simp only [Marker,flip_u,flip_q,neg_neg]
  refine ⟨by omega,by omega,fun b _ hb => ?_⟩
  exact ha.trans_le (le_of_not_gt fun he => by have := h.floor _ he;omega)

end Erdos195.Branch.Grid
