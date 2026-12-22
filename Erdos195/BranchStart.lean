import Erdos195.BranchTree

/-! # Buying the initial state without any bound on the times of fixed points -/

namespace Erdos195.Branch.Grid
open Beacon

variable {M : Budget} {j : ℤ} {k : ℕ} (v : Grid M k)

private theorem reserve (d : ℕ) :
    ∃ B : ℤ, 1 ≤ B ∧ ∀ b, B ≤ v.u b → Cover (Low v (v.q b) B) d := by
  let z := max 1 (1-v.r)
  let S := Finset.Icc z (z+2^d)
  obtain ⟨W,hW⟩ := prior v.east.inj (S.sup v.q+1)
  let B := max W (v.u (z+2^d))
  have hz : 1 ≤ v.u z := by
    have := le_mul_of_one_le_left (show 0 ≤ z by unfold z;omega) (step (k := k))
    unfold u z at *
    omega
  have he : v.u z ≤ B := le_trans (v.mono (by have := step (k := d);omega)) (le_max_right _ _)
  refine ⟨B,hz.trans he,fun b hb r => ?_⟩
  let a := z+(r-z)%2^d
  have ha : z ≤ a ∧ a ≤ z+2^d := by
    have := Int.emod_nonneg (r-z) (by positivity : (2:ℤ)^d ≠ 0)
    have := Int.emod_lt_of_pos (r-z) (by positivity : (0:ℤ)<2^d)
    unfold a;omega
  have ht := hW (v.u b) ((le_max_left _ _).trans hb)
  change S.sup v.q + 1 ≤ v.q b at ht
  have := Finset.le_sup (f := v.q) (show a ∈ S from Finset.mem_Icc.mpr ha)
  refine ⟨-((r-z)/2^d),?_⟩
  rw [show r+2^d*(-((r-z)/2^d))=a by
    unfold a;rw [mul_neg];have := Int.emod_add_mul_ediv (r-z) (2^d);omega]
  exact ⟨by omega,hz.trans (v.mono ha.1),(v.mono ha.2).trans (le_max_right _ _)⟩

private theorem launch {e : ℕ} (lv : v.Live e) (hj : Phase v.q j) (d : ℕ) (hd : d ≤ 31) :
    ∃ B : ℤ, 1 ≤ B ∧ ∀ b, B ≤ v.u b → b%2 ≠ j →
      Cover (High (v.down j) (v.q b) (2*v.u b-B)) d := by
  obtain ⟨T,_,h⟩ := lv.chart.jet hj
  let B := max 1 (v.u T)
  refine ⟨B,le_max_left _ _,fun b hb hp x => ?_⟩
  have := hj.bit
  obtain ⟨z,hz,hz',hh⟩ := h b (v.strict.le_iff_le.mp ((le_max_right _ _).trans hb))
    hp (2*(b-x)-j) (by omega)
  obtain ⟨t,ht⟩ := (pow_dvd_pow _ (show d+1 ≤ 32 by omega)).trans hz'
  rw [pow_succ',mul_assoc] at ht
  have hu : v.u z ≤ B := (v.mono hz).trans (le_max_right _ _)
  refine ⟨-t,High.down.mpr ?_⟩
  rw [mul_neg,show 2*(x+-(2^d*t))+j=2*b-z by omega]
  exact ⟨hh,by rw [v.echo];omega⟩

/-- Only the fast descendants at the end of the warmup need a ceiling. -/
def Ring {k : ℕ} (u : Grid M k) : ℕ → Prop
  | 0 => ∃ U : ℤ, ∀ (n : ℕ) (L H : ℤ), Stock u n L H 23 → H < U
  | m+1 => ∀ j, Phase u.q j → Ring (u.down j) m

theorem ring (m : ℕ) (lv : v.Live (19+m)) (hs : Split v.w) : Ring v m := by
  induction m generalizing k with
  | zero =>
    obtain ⟨U,hu⟩ := ceiling M k
    exact ⟨U,fun n L H => hu v n L H hs lv⟩
  | succ m ih => exact fun j _ => ih _ (lv.down j) hs

private theorem warm (m : ℕ) (lv : v.Live (19+m)) (hm : m ≤ 8) (hs : Ring v m) :
    ∃ R : ℤ, 1 ≤ R ∧ ∀ (n : ℕ) (H T : ℤ), R ≤ T → T ≤ H →
      128*T ≤ 2^m*(H-T) → Floor v n T → Cover (High v n H) (23+m) → False := by
  induction m generalizing k with
  | zero =>
    obtain ⟨U,hu⟩ := hs
    obtain ⟨B,hb,h⟩ := v.reserve 23
    refine ⟨max U B,by omega,fun n H T ht hh he hf hw => ?_⟩
    rw [pow_zero,one_mul] at he
    obtain ⟨b,hb'⟩ := hw 0
    have := hb'.2
    have hl := h _ (show B ≤ v.u (0+2^(23+0)*b) by omega)
    have hs : Stock v n 1 H 23 := ⟨T,le_rfl,by omega,by omega,hf,
      hl.mono fun _ hx => ⟨hx.1.trans hb'.1,hx.2.1,hx.2.2.trans (by omega)⟩,hw⟩
    have := hu _ _ _ hs
    omega
  | succ m ih =>
    obtain ⟨j,hj⟩ := lv.phase
    obtain ⟨U,_,hu⟩ := ih (v.down j) (lv.down j) (by omega) (hs j hj)
    obtain ⟨B,hb,h⟩ := v.launch lv hj (23+m) (by omega)
    refine ⟨max U B,by omega,fun n H T ht hh he hf hw => ?_⟩
    obtain ⟨b,hb'⟩ := hw.weaken (show 1 ≤ 23+m.succ by omega) (1-j)
    have := hj.bit
    let x := 1-j+2^1*b
    have hx : H ≤ v.u x := hb'.2
    have hl := h x (by omega) (by unfold x;norm_num;omega)
    apply hu n (2*v.u x-B) T (by omega) (by omega) _ (hf.down _)
      (hl.mono fun _ ha => ⟨ha.1.trans hb'.1,ha.2⟩)
    rw [pow_succ,mul_assoc] at he
    exact he.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity))

theorem prepare (lv : v.Live 28) (hs : Ring v 9) (hj : Phase v.q j) :
    ∃ R : ℤ, 1 ≤ R ∧ ∀ b, R ≤ v.u b → b%2 ≠ j →
      (∀ a, v.q a < v.q b → a%2 = j → -v.u b ≤ v.u a) → False := by
  obtain ⟨U,hu,h⟩ := (v.down j).warm 8 (lv.down j) le_rfl (hs j hj)
  obtain ⟨B,hb,hl⟩ := v.launch lv hj (23+8) le_rfl
  have := hj.bit
  refine ⟨max U (2*B),by omega,fun b he hp hf => ?_⟩
  apply h (v.q b) (2*v.u b-B) (v.u b) (by omega) (by omega)
    (by norm_num;omega) _ (hl _ (by omega) hp)
  intro x hx
  rw [down_u]
  rw [down_q] at hx
  exact hf _ hx (by omega)

end Erdos195.Branch.Grid
