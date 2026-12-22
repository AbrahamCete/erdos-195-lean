import Erdos195.GaleNet

/-! # The outermost occupied octave of a corrected density profile

The toll is fixed once. The last octave above a given level always pays for
a good row estimate, without searching through unrelated time thresholds.
-/

namespace Erdos195.Gale
open Erdos195.Squall Finset Filter

noncomputable def fee (F : ℕ → ℝ) (i : ℕ) := 512*(1/F i+1/(i:ℝ)^2)
noncomputable def drift (F : ℕ → ℝ) (i : ℕ) := ∑' j, fee F (j+i)

structure Price (F : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < F i
  sum : Summable (fun i => 1/F i)

/-- The last level exceeding the indicated corrected density. -/
structure Last (p : Ranking) (F : ℕ → ℝ) (T : ℕ) (α : ℝ) (k : ℕ) : Prop where
  here : α + drift F k < mass p blank T (2^k)
  after : ∀ j > k, mass p blank T (2^j) ≤ α + drift F j

variable {p : Ranking} {F : ℕ → ℝ} {T U k l X : ℕ} {α β ε : ℝ}

theorem Price.nonneg (hf : Price F) (i) : 0 ≤ fee F i := by
  have := hf.pos i
  unfold fee
  positivity

theorem Price.summable (hf : Price F) : Summable (fee F) :=
  (hf.sum.add (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))).mul_left _

theorem Price.drift_add (hf : Price F) (k : ℕ) : drift F k = fee F k + drift F (k+1) := by
  have hh := ((summable_nat_add_iff k).mpr hf.summable).tsum_eq_zero_add
  simpa only [drift,zero_add,add_assoc,add_comm 1 k] using hh

theorem mass_time (p : Ranking) (h : T ≤ U) (X : ℕ) :
    mass p blank T X ≤ mass p blank U X := by
  unfold mass
  gcongr
  unfold count
  apply sum_le_sum
  intro i _
  unfold tick
  split_ifs with a b <;> try omega
  exact False.elim (b (a.imp_right (fun g => g.trans_le h)))

theorem Last.order (h : Last p F T α k) (v : Last p F U β l)
    (ht : T ≤ U) (ha : β ≤ α) : k ≤ l := by
  by_contra! hbad
  have := h.here
  have := v.after k hbad
  linarith [mass_time p ht (2^k)]

theorem Last.unique (h : Last p F T α k) (v : Last p F T α l) : k=l :=
  (h.order v le_rfl le_rfl).antisymm (v.order h le_rfl le_rfl)

theorem Last.dip (h : Last p F T α k) (hf : Price F) (hk : 0 < k) :
    ∃ b : ℕ, (2:ℝ)^b < F k ∧ 2^b < k^2 ∧ Dip p T (2^k) (2^b) := by
  have hh := h.here
  rw [hf.drift_add] at hh
  have hn := h.after (k+1) (by omega)
  rw [pow_succ' (2:ℕ) k] at hn
  have hu : mass p blank T (2^k) ≤ 1 := by
    rw [mass_blank]
    exact Outward.density_le _ _ (by positivity)
  have hv : 0 ≤ mass p blank T (2*2^k) := by unfold mass;positivity
  have hd : fee F k < mass p blank T (2^k) - mass p blank T (2*2^k) := by linarith
  obtain ⟨b,hb,hc,he⟩ := threshold (hf.pos k) (by positivity) hd (by linarith)
  refine ⟨b,hb,by exact_mod_cast hc,?_⟩
  unfold Dip
  push_cast
  linarith

theorem Price.choose (hf : Price F) (hp : Function.Injective p)
    (he : 0 < ε) (J : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ α : ℝ, 0 ≤ α → α+ε ≤ 1 →
    ∃ k ≥ J, Last p F T α k ∧ ∀ j ≥ k, drift F j < ε := by
  classical
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((tendsto_sum_nat_add (fee F)).eventually (gt_mem_nhds he))
  let a := J+K
  obtain ⟨S,hS⟩ := begin_mass p (2^a) (by positivity)
  filter_upwards [eventually_ge_atTop S] with T ht
  intro α ha hb
  obtain ⟨M,hM⟩ := eventually_atTop.1 (end_mass hp T)
  let q (j : ℕ) := α+drift F j < mass p blank T (2^j)
  have e : q a := by
    have := (hS blank).symm.le.trans (mass_time p ht _)
    have hd : drift F a < ε := hK a (by unfold a;omega)
    unfold q
    linarith
  let k := Nat.findGreatest q (a+M)
  have hk : a ≤ k := Nat.le_findGreatest (by omega : a ≤ a+M) e
  refine ⟨k,by unfold a at hk;omega,⟨Nat.findGreatest_spec (by omega : a ≤ a+M) e,?_⟩,
    fun j hj => hK j (by unfold a at hk;omega)⟩
  intro j hj
  by_cases hu : j ≤ a+M
  · exact le_of_not_gt (Nat.findGreatest_is_greatest (P := q) hj hu)
  rw [hM j (by omega)]
  exact add_nonneg ha (tsum_nonneg fun _ => hf.nonneg _)

end Erdos195.Gale
