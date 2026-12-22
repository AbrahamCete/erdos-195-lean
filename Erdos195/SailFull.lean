import Erdos195.SailTest
import Erdos195.SurgeTone

/-!
# Almost every column path on each individual ray

The packet tail is always measured at the whole step; an arbitrarily
large h does not permit matching the sampled path only at level j−h.
-/

namespace Erdos195.Sail
open Tide Surf Filter

variable {p : Ranking} {x : ℤ} {m i j M J : ℕ} {t : Test}

def reserve (t : Test) (h : ℕ) := 3*t.a h+8

theorem reserve_cheap (t : Test) : Surge.Cheap (reserve t) := by
  have h₀ : Summable (fun i : ℕ => 1/(2:ℝ)^i) := by
    simpa only [one_div,inv_pow] using summable_geometric_two
  unfold Surge.Cheap
  apply (((show Summable (fun i => (t.a i : ℝ)/2^i) from t.cheap).mul_left 3).add
    (h₀.mul_left 8)).congr
  intro i
  simp only [reserve,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul]
  ring

theorem record_single (hp : Function.Injective p) (h4 : (bank p m).Sealed)
    (ht : ∀ y : ℤ, M ≤ y.natAbs → t.N ≤ p y) (hm : m ≥ M+t.N) (hj : J ≤ j)
    (h : (2:ℝ)^j ≤ cap t.B m) (e : Event (bank p m) j x) :
    (trace (union p t) J).mark j x := by
  rcases e with ⟨hb,he⟩|he
  · obtain ⟨s,hs⟩ := turn_signed hp he
    obtain ⟨hl,_,hu⟩ := t.price h (k := 0) (by rw [pow_zero];omega)
    rw [add_zero] at hl
    exact ⟨j,hj,le_rfl,x,⟨(false,s),m,by omega,hl,
      show single p t s m j x from ⟨hu,x,hb,by simp,hs,late ht (by omega) hb⟩⟩,by simp⟩
  exact (no_crash h4 _ _ he).elim

theorem record_group (hp : Function.Injective p) (h4 : (bank p m).Sealed)
    (ht : ∀ y : ℤ, M ≤ y.natAbs → t.N ≤ p y) (hm : m ≥ M+t.N) (hj : J ≤ j)
    (h : (2:ℝ)^j ≤ cap t.B m) (hi : 2^i ≤ 8*(m+1))
    (e : Signal (bank p m) (j+i) (reserve t i) x) :
    (trace (union p t) J).mark (j+i) x := by
  rcases e with he|he
  · obtain ⟨E,hE⟩ := gather (b := t.a i) hp he (by unfold reserve;omega)
    obtain ⟨hl,hu,h₀⟩ := t.price h hi
    have hs : ∃ s : Bool, ∀ y ∈ E, signed p s y (2^(j+i)) := by
      rcases hE.direction with he|he
      · exact ⟨true,he⟩
      exact ⟨false,he⟩
    obtain ⟨s,hs⟩ := hs
    refine ⟨j+i,by omega,le_rfl,x,⟨(true,s),m,by omega,hl,?_⟩,by simp⟩
    exact show group p t s m (j+i) x from
      ⟨hu,j,i,rfl,h₀,hi,E,hE,fun y hy => ⟨hs y hy,late ht (by omega) (hE.window y hy)⟩⟩
  exact (no_crash h4 _ _ he).elim

/-- Full limiting mass, for every positive reciprocal-summable price,
every cheap packet tariff and every cutoff. -/
theorem sail (hp : Function.Injective p) (h4 : Surge.TailFree p) (t : Test) (J : ℕ) :
    (trace (union p t) J).size = 1 := by
  obtain ⟨M,ht⟩ := radius hp t.N
  obtain ⟨R,hR⟩ := h4
  refine Audit.full (J := J) (M := M+t.N+R.natAbs) hp (reserve_cheap t)
    (cap_pos t.pos) (cap_sum t.pos t.sum) ?_
  intro m hm j hj h
  have hs : (bank p m).Sealed := by
    apply hR
    have := Nat.lt_two_pow_self (n := m)
    have : ((2^m:ℕ):ℤ)=2^m := by push_cast;rfl
    omega
  exact ⟨fun _ => record_single hp hs ht (by omega) hj h,
    fun _ hi _ => record_group hp hs ht (by omega) hj h hi⟩

theorem tend (hp : Function.Injective p) (h4 : Surge.TailFree p) (t : Test) (J : ℕ) :
    Tendsto (trace (union p t) J).share atTop (nhds 1) := by
  simpa only [sail hp h4 t J] using (trace (union p t) J).tend

end Erdos195.Sail
