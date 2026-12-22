import Erdos195.GaleMix

/-! # At most one extra visited site between two adjacent rows -/

namespace Erdos195.Gale
open Erdos195.Squall Finset

def guard (k : ℕ) := 40*quota (k+1)

/-- The rows occupy [0,m) and [m,2m). -/
def Patch (p : Ranking) (T k m : ℕ) :=
  Field p T (-(↑(guard k*m:ℕ))) (↑((guard k+2)*m:ℕ)-1)

noncomputable def tally (p : Ranking) (T m i : ℕ) :=
  count (tick p blank T) (m*i) m

variable {p : Ranking} {T j k a b r m : ℕ}

theorem tick_paint (p : Ranking) (T i : ℕ) :
    (tick p blank T i:ℤ) = paint p T i := by
  simp [tick,blank,paint]

theorem tally.loss (h : tally p T m 1 < tally p T m 0) :
    (∃ i : ℕ, i < m ∧ paint p T i = 1) ∧ (∃ i : ℕ, m ≤ i ∧ i < 2*m ∧ paint p T i = 0) := by
  unfold tally at h
  rw [mul_one,mul_zero] at h
  constructor
  · by_contra! no
    have hh : count (tick p blank T) 0 m = 0 := by
      exact sum_eq_zero fun i hi => by
        have := no i (mem_range.mp hi)
        have := paint.bit p T i
        have e := tick_paint p T i
        rw [zero_add];omega
    omega
  · by_contra! no
    have hh : count (tick p blank T) m m = m := by
      unfold count
      rw [sum_congr rfl (g := fun _ => 1) (fun i hi => ?_)]
      · simp
      · have := mem_range.mp hi
        have := no (m+i) (by omega) (by omega)
        have := paint.bit p T (↑(m+i:ℕ))
        have := tick_paint p T (m+i)
        omega
    have := count.unit (fun i => tick_le (p := p) (M := blank) (T := T) (a := i)) 0 m
    omega

theorem tally.halves (p : Ranking) (T m i : ℕ) :
    tally p T (m*2) i = tally (sub p 0 2) T m i + tally (sub p 1 2) T m i := by
  have hh (r : ℕ) :
      lane (tick p blank T) (m*2*i+r) 2 m = tally (sub p r 2) T m i := by
    unfold lane tally count
    apply sum_congr rfl
    intro a _
    have hz : ↑(m*2*i+r+2*a:ℕ) = (r:ℤ)+↑(m*i+a:ℕ)*2 := by push_cast;ring
    apply Int.ofNat_inj.mp
    rw [tick_paint,tick_paint,paint.sub,hz]
  unfold tally
  rw [show (m*2)=2*m by omega,count.split,sum_range_succ,sum_range_succ,sum_range_zero,
    zero_add]
  simpa only [add_zero,Nat.cast_zero,Nat.cast_one,mul_comm 2,tally] using
    congrArg₂ (·+·) (hh 0) (hh 1)

theorem Patch.child (w : Patch p T k (m*2)) (hm : 0 < m) (r : ℕ) (hr : r < 2) :
    Patch (sub p r 2) T k m := by
  unfold Patch at *
  have hm' : (0:ℤ) ≤ (guard k:ℤ)*m := by positivity
  apply w.line (by decide)
  · unfold Inside;push_cast;ring_nf;omega
  · unfold Inside;push_cast;ring_nf;omega

theorem Patch.fork (w : Patch p T k (m*2)) (hm : m*2 ≤ 2^k)
    (e : tally (sub p 0 2) T m 1 < tally (sub p 0 2) T m 0)
    (f : tally (sub p 1 2) T m 1 < tally (sub p 1 2) T m 0) : False := by
  obtain ⟨⟨a,ha,ea⟩,b,hb,hb',eb⟩ := tally.loss e
  obtain ⟨⟨x,hx,ex⟩,y,hy,hy',ey⟩ := tally.loss f
  rw [paint.sub] at ea eb ex ey
  have hd : (4*(m:ℤ)) ≤ 2^(k+1) := by
    rw [pow_succ]
    have h' : (m:ℤ)*2 ≤ 2^k := by exact_mod_cast hm
    omega
  unfold Patch at w
  have he : rim (k+1) (4*m) = ↑(guard k*(m*2):ℕ) := by
    unfold rim guard;push_cast;ring
  have hf : ↑((guard k+2)*(m*2):ℕ) = (guard k*(m*2):ℕ)+4*(m:ℤ) := by push_cast;ring
  apply w.block hd ea ex ey eb <;> try rw [he]
  all_goals omega

theorem Patch.tally (w : Patch p T k (2^j)) (hj : j ≤ k) :
    tally p T (2^j) 0 ≤ tally p T (2^j) 1 + 1 := by
  induction j generalizing p with
  | zero =>
    simp only [pow_zero,tally,count,sum_range_one]
    exact (tick_le.trans (by omega))
  | succ j ih =>
    rw [pow_succ] at w ⊢
    rw [tally.halves,tally.halves]
    have a := ih (w.child (by positivity) 0 (by decide)) (by omega)
    have b := ih (w.child (by positivity) 1 (by decide)) (by omega)
    simp only [Nat.cast_zero,Nat.cast_one] at a b
    have c := w.fork (by rw [←pow_succ];exact Nat.pow_le_pow_right (by decide) hj)
    by_contra! h
    exact c (by omega) (by omega)

end Erdos195.Gale
