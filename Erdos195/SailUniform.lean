import Erdos195.SailRefine
import Erdos195.SurfSizes

/-!
# One alternative and one direction before every tariff and time cut

The lower bound one quarter is simultaneous over the entire directed
family of tests, not just over a countable list chosen in advance.
-/

namespace Erdos195.Sail
open Tide Surf Shoal Finset

def Uniform (p : Ranking) (s : Kind) :=
  ∀ (t : Test) (J : ℕ), 1 ≤ 4*(trace (prize p t s) J).size

variable {p : Ranking} {s : Kind}

theorem votes (hp : Function.Injective p) (h4 : Surge.TailFree p) (t : Test) (J : ℕ) :
    1 ≤ ∑ s : Kind, (trace (prize p t s) J).size := by
  rw [←sail hp h4 t J]
  apply ciSup_le
  intro n
  let A (s : Kind) := (trace (prize p t s) J).mark n
  apply le_trans (b := frac n (fun x => ∃ s ∈ univ, A s x))
  · apply frac_mono
    rintro u _ ⟨j,hj,hk,y,⟨s,hy⟩,hd⟩
    exact ⟨s,mem_univ _,j,hj,hk,y,hy,hd⟩
  exact (frac_ex n univ A).trans (sum_le_sum fun _ _ => Stop.share_size _ n)

/-- Neither the selected sign nor the selected alternative depends
on the price, packet demand or time and depth cuts. -/
theorem uniform (hp : Function.Injective p) (h4 : Surge.TailFree p) : ∃ s, Uniform p s := by
  classical
  by_contra! h
  have he (s : Kind) : ∃ (t : Test) (J : ℕ), 4*(trace (prize p t s) J).size < 1 := by
    have := h s
    unfold Uniform at this;push Not at this;exact this
  choose t J ht using he
  obtain ⟨v,hv⟩ := Test.directed t univ (t (false,false))
  let M := univ.sup J
  have hl (s : Kind) (_ : s ∈ univ) : 4*(trace (prize p v s) M).size < 1 := by
    have hc : (trace (prize p v s) M).size ≤ (trace (prize p (t s) s) (J s)).size :=
      trace_mono (fun _ _ => (hv _ (mem_univ s)).weaken) (le_sup (mem_univ s))
    exact lt_of_le_of_lt (by gcongr) (ht s)
  have hc := sum_lt_sum_of_nonempty univ_nonempty hl
  rw [←mul_sum,sum_const,nsmul_eq_mul,show (univ : Finset Kind).card = 4 by decide] at hc
  norm_num at hc
  linarith [votes hp h4 v M]

theorem Uniform.strong (w : Uniform p s) (t : Test) :
    Strong (fun _ _ => prize p t s) :=
  fun _ _ => persistent (by norm_num) (w t)

theorem Uniform.exceeds (w : Uniform p s) (t : Test) (J : ℕ)
    {u : ℕ → ℝ} (hu : Summable u) : ∃ j ≥ J, u j < flux (prize p t s) j :=
  (w.strong t).exceeds 0 0 J hu

theorem Uniform.many (w : Uniform p s) (t : Test) (h M J : ℕ) :
    ∃ j ≥ J, M*2^j < price h j*(sites (prize p t s) j).card :=
  (w.strong t).many 0 0 h M J

end Erdos195.Sail
