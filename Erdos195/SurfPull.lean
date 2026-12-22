import Erdos195.SurfLimit

/-! # Restriction and projection to mesh lanes -/

namespace Erdos195.Surf
open Erdos195.Span Finset Tide Flare

variable {Z : Stop} {i j k h n : ℕ} {a s f O O' r x : ℤ} {p : Ranking}

theorem Stop.pull_bound (Z : Stop) (s : ℤ) (hf : 0 < f) (i : ℕ) :
    (Z.pull s f).share i ≤ f*Z.share i := by
  let z (x : ℤ) := flag (Z.mark i) (s+x)
  have hn (x : ℤ) : 0 ≤ z x := by unfold z flag;split <;> norm_num
  have he : ∑ x ∈ row (f*2^i), z x = f*∑ x ∈ row (2^i), z x := by
    rw [mul_comm f,sum_row (by positivity)]
    have hh (r : ℤ) (t : ℤ) : z (r+2^i*t) = z r := by
      have hm := Period.same (Z.tile i) (x := s+(r+2^i*t)) (y := s+r)
        (by rw [←add_assoc,Int.add_mul_emod_self_left])
      unfold z flag;rw [hm]
    simp_rw [hh]
    have hc : ((row f).card:ℝ) = f := by exact_mod_cast wt_row hf.le
    simp only [sum_const,nsmul_eq_mul,hc,mul_sum]
  have ha : ∑ x ∈ row (2^i), z (f*x) ≤ ∑ x ∈ row (f*2^i), z x := by
    rw [sum_row hf]
    simpa using single_le_sum (f := fun r => ∑ x ∈ row (2^i), z (r+f*x))
      (fun r _ => sum_nonneg fun _ _ => hn _) (mem_row.mpr ⟨le_rfl,hf⟩)
  rw [he] at ha
  have hc : ∑ x ∈ row (2^i), z x = ∑ x ∈ row (2^i), flag (Z.mark i) x := by
    have hu := Period.shift (Z.tile i) s
    exact (div_left_inj' (by positivity : (2:ℝ)^i ≠ 0)).mp hu
  rw [hc] at ha
  unfold share frac avg
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right ha (by positivity)

theorem Stop.pull_size (Z : Stop) (s : ℤ) (hf : 0 < f) :
    (Z.pull s f).size ≤ f*Z.size :=
  ciSup_le fun i => (Z.pull_bound s hf i).trans
    (mul_le_mul_of_nonneg_left (Z.share_size i) (by positivity))

/-- The mask may deliberately stop even good columns. -/
def Veil (p : Ranking) (Z : Stop) (O : ℤ) (n h : ℕ) :=
  ∀ (a z : ℤ) (i : ℕ), O-2^(n+h) ≤ a → 0 < z → z ≤ 2^h → i ≤ n+h →
    Desc p a (z*2^i) → Z.mark i a

theorem Veil.pull (v : Veil p Z O n h) (hf : 0 < f) (hi : i+j ≤ n+h)
    (hu : f*2^j ≤ 2^h) (hs : O-2^(n+h) ≤ s+f*(O'-2^(i+j))) :
    Veil (lane p s f) (Z.pull s f) O' i j := by
  intro a z l ha hz hb hl hd
  refine v _ (f*z) l (hs.trans (by gcongr)) (mul_pos hf hz)
    ((mul_le_mul_of_nonneg_left hb hf.le).trans hu) (hl.trans hi) ?_
  unfold Desc lane at hd
  unfold Desc
  ring_nf at hd ⊢
  exact hd

theorem Veil.down (v : Veil p Z 0 (k+i) h) (hr : 0 ≤ r) :
    Veil (lane p r (2^k)) (Z.part k r) 0 i h := by
  intro a z l ha hz hb hl hd
  have he : Desc p (2^k*a+r) (z*2^(k+l)) := by
    unfold Desc lane at hd
    unfold Desc
    rw [pow_add]
    ring_nf at hd ⊢
    exact hd
  apply v _ _ _ _ hz hb (by omega) he
  rw [add_assoc,pow_add]
  linarith [mul_le_mul_of_nonneg_left ha (by positivity : (0:ℤ) ≤ 2^k)]

theorem Veil.shrink (v : Veil p Z O n h) (hi : i ≤ n) : Veil p Z O i h := by
  intro a z l ha hz hb hl hd
  have hh : (2:ℤ)^(i+h) ≤ 2^(n+h) := pow_le_pow_right₀ (by decide) (by omega)
  exact v a z l (by omega) hz hb (by omega) hd

end Erdos195.Surf
