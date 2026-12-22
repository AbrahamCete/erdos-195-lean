import Erdos195.RillGrow
import Erdos195.FlarePort

/-! # A comparison distance of S^n at width Q^n, for S close to Q² -/

namespace Erdos195.Rill
open Flare Outward Finset

structure Plan (J Q R S : ℕ) (Z : ℤ) : Prop extends Rates Q R S where
  width : Q=2^J
  words : (J+1)^2 ≤ R
  fee : 100*(2^J+18) ≤ Z
  start : 36*(Q:ℤ)^4 ≤ Z

variable {p : Ranking} {J Q R S n : ℕ} {O Z M x y q : ℤ}

private theorem first {T w : ℕ} (h : ∀ i : ℕ, i < w → T ≤ p i) :
    mass p T 0 w = 0 := by
  unfold mass
  refine sum_eq_zero fun i hi => ?_
  simpa using not_lt.mpr (h i (mem_range.mp hi))

private theorem last {T w u : ℕ} (h : ∀ i : ℕ, i < w → p (↑(u+i)) < T) :
    mass p T u w = w := by
  unfold mass
  have hh : ∑ _ ∈ range w, (1:ℕ) = w := by simp
  refine Eq.trans ?_ hh
  exact sum_congr rfl fun i hi => ite_eq_left (h _ (mem_range.mp hi))

/-- Peel the endpoints off any comparison, leaving just the obstruction
to transporting an empty strip to a full one on the given lane. -/
theorem band_join {w D : ℕ} (hw : q*(w:ℤ) ≤ Z) (hw' : 0 < w) (hq : 0 < q)
    (hd : y-x ≤ D) (r : ℤ)
    (h : ∀ a : ℤ, ∀ L : ℕ, x < a → w ≤ L → L ≤ D →
      mass (lane p a q) (p x) 0 w = 0 →
      mass (lane p a q) (p x) (L-w) w = w → False) :
    Connect p x y Z q r := by
  have hhq := (le_mul_of_one_le_right hq.le
    (by exact_mod_cast (show 1 ≤ w from hw') : 1 ≤ (w:ℤ))).trans hw
  intro hl hs ht
  let a := x+1+(r-(x+1))%q
  have ha : x < a ∧ a ≤ x+q := by
    have := Int.emod_nonneg (r-(x+1)) hq.ne'
    have := Int.emod_lt_of_pos (r-(x+1)) hq
    unfold a;omega
  have he (i : ℤ) : q ∣ a+q*i-r := by
    refine ⟨i-(r-(x+1))/q,?_⟩
    have := Int.emod_add_mul_ediv (r-(x+1)) q
    rw [mul_sub]; unfold a;omega
  let L := ((y-1-a)/q+1).toNat
  have heq : (L:ℤ)=(y-1-a)/q+1 :=
    Int.toNat_of_nonneg (by have := Int.ediv_nonneg (show 0 ≤ y-1-a by omega) hq.le;omega)
  have hc : a+q*L-q ≤ y-1 ∧ y-1 < a+q*L := by
    have lo := Int.ediv_mul_le (y-1-a) hq.ne'
    have up := Int.lt_ediv_add_one_mul_self (y-1-a) hq
    rw [heq,mul_comm q,add_mul,one_mul];rw [add_mul,one_mul] at up
    omega
  have hL : w ≤ L := by
    have : (w:ℤ) ≤ L := le_of_mul_le_mul_left (by omega : q*(w:ℤ) ≤ q*L) hq
    exact_mod_cast this
  have hu : L ≤ D := by
    have hh := le_mul_of_one_le_left (show 0 ≤ (L:ℤ)-1 by omega) (show 1 ≤ q by omega)
    rw [mul_sub,mul_one] at hh
    exact_mod_cast (show (L:ℤ) ≤ (D:ℤ) by omega)
  by_contra! hbad
  apply h a L ha.1 hL hu
  · apply first
    intro i hi
    have hh := mul_lt_mul_of_pos_left (show (i:ℤ) < (w:ℤ) by exact_mod_cast hi) hq
    have := mul_nonneg hq.le (show 0 ≤ (i:ℤ) by omega)
    exact (hs _ (by omega) (by omega) (he i)).le
  apply last
  intro i hi
  let j : ℤ := ↑(L-w+i)
  have h₁ : (L:ℤ)-(w:ℤ) ≤ j ∧ j < L := by
    have hi' : (i:ℤ) < (w:ℤ) := by exact_mod_cast hi
    unfold j;rw [Nat.cast_add,Nat.cast_sub hL];omega
  have h₂ := mul_le_mul_of_nonneg_left h₁.1 hq.le
  rw [mul_sub] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (show j+1 ≤ L by omega) hq.le
  rw [mul_add,mul_one] at h₃
  exact (ht _ (by omega) (by omega) (he j)).trans_le hbad

theorem Well.bridge (h : Well p O Z M) (pl : Plan J Q R S Z)
    (hn : 4 ≤ n) (hm : (Q:ℤ)^n ≤ M) (ho : O ≤ x) (hq : 0 < q) (hb : q ≤ 36)
    (hd : y-x ≤ (S:ℤ)^n) (r : ℤ) : Connect p x y Z q r := by
  have ht' : 1 ≤ (Q:ℤ) := by have := pl.big;omega
  apply band_join (w := Q^4) (D := S^n)
  · push_cast
    exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans pl.start
  · have := pl.big
    positivity
  · exact hq
  · exact_mod_cast hd
  intro a L ha hL hu
  apply pl.transport hL hu hn
  intro i hi
  exact h.step (by omega) hq hb pl.fee pl.width pl.words
    ((pow_le_pow_right₀ ht' hi).trans hm) _

theorem Well.access (h : Well p O Z M) (pl : Plan J Q R S Z)
    (hn : 4 ≤ n) (hm : (Q:ℤ)^n ≤ M) :
    Access p O 0 ((S:ℤ)^n) := by
  have hz := h.big
  have w := h.ground (H := Z) (by omega) le_rfl
  refine ⟨⟨h.ground (by positivity) (by norm_num;omega),h.inj⟩,?_,?_⟩
  · intro x y g hx hy hd hp hg he hu
    exact (h.bridge pl hn hm hx (q := 2*g) (by omega) (by omega) hd (y-g)).arriving
      w hx hy hp hg he (by omega)
  intro x y g hx hy hd hp hg he hu
  exact (h.bridge pl hn hm hx (q := 2*g) (by omega) (by omega) hd (x+g)).leaving
    w hx hy hp hg he (by omega)

end Erdos195.Rill
