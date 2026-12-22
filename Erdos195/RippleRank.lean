import Erdos195.RippleBias

/-!
# Every four-free order on a large interval has a biased rank cut

No conditions are imposed on the order near the endpoints. Use at
most 8192 consecutive rank bins; the zeroth site can be inserted at
any distinct rank.
-/

namespace Erdos195.Ripple
open Finset
open scoped BigOperators
noncomputable section

variable {N : ℕ} [NeZero N] {p : ZMod N → ℕ}

def rank (p : ZMod N → ℕ) (x : ZMod N) : ℕ := #{y | p y < p x}

theorem rank_mono {x y : ZMod N} (h : p x ≤ p y) : rank p x ≤ rank p y := by
  exact card_le_card (fun _ hz =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.trans_le h⟩)

theorem rank_strict {x y : ZMod N} (h : p x < p y) : rank p x < rank p y := by
  refine card_lt_card ⟨fun _ hz => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hz).2.trans h⟩,?_⟩
  intro t
  exact lt_irrefl _ (mem_filter.mp (t (mem_filter.mpr ⟨mem_univ x,h⟩))).2

theorem rank_inj (hp : Function.Injective p) : Function.Injective (rank p) := by
  intro x y e
  apply hp
  rcases lt_trichotomy (p x) (p y) with l | l | l
  · exact ((rank_strict l).ne e).elim
  · exact l
  · exact ((rank_strict l).ne e.symm).elim

theorem rank_lt (p : ZMod N → ℕ) (x : ZMod N) : rank p x < N := by
  have B : ({y | p y < p x} : Finset (ZMod N)) ⊂ (univ : Finset (ZMod N)) := by
    refine ⟨subset_univ _,fun h => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (h (mem_univ x))).2
  simpa only [rank,card_univ,ZMod.card] using card_lt_card B

def span (N : ℕ) : ℕ := N/8192+1

def bin (p : ZMod N → ℕ) (x : ZMod N) : Fin 8192 :=
  ⟨rank p x / span N,by have := rank_lt p x; apply (Nat.div_lt_iff_lt_mul
    (by unfold span; omega)).mpr; unfold span; omega⟩

theorem bin_card (hp : Function.Injective p) (a : Fin 8192) :
    #{x | a = bin p x} ≤ span N := by
  have B : #{x | a = bin p x} ≤ #(range (span N)) := by
    refine card_le_card_of_injOn (fun x => rank p x % span N)
      (fun x _ => mem_range.mpr (Nat.mod_lt _ (by unfold span; omega))) ?_
    intro x hx y hy e
    have d : rank p x / span N = rank p y / span N :=
      congrArg Fin.val ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    apply rank_inj hp
    change rank p x % span N = rank p y % span N at e
    calc
      _ = rank p x % span N + span N * (rank p x / span N) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [e,d,Nat.mod_add_div]
  simpa only [card_range] using B

theorem bin_small (hp : Function.Injective p) (large : 8192 ≤ N) :
    collision (bin p) ≤ 1/4096 := by
  refine expect_le univ_nonempty fun x _ => ?_
  simp only [tie,Fintype.expect_eq_sum_div_card,sum_boole,ZMod.card]
  have z : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply (div_le_div_iff₀ z (by norm_num : (0:ℝ) < 4096)).mpr
  have B := bin_card hp (bin p x)
  unfold span at B
  exact_mod_cast (show #{y | bin p x = bin p y} * 4096 ≤ 1*N by omega)

theorem bin_safe (h : Safe p) : Safe (bin p) := by
  have l {x y : ZMod N} (t : bin p x < bin p y) : p x < p y := by
    by_contra! e
    exact t.not_ge (show bin p y ≤ bin p x from Nat.div_le_div_right (rank_mono e))
  intro x d hx hd b
  have v := h x d hx hd b
  exact ⟨fun ⟨a,b,c⟩ => v.1 ⟨l a,l b,l c⟩,fun ⟨a,b,c⟩ => v.2 ⟨l a,l b,l c⟩⟩

def cut (p : ZMod N → ℕ) (t : ℕ) (x : ZMod N) : ℝ :=
  if rank p x < t then 1 else 0

theorem pin_cut (p : ZMod N → ℕ) (a : Fin 8192) (x : ZMod N) :
    pin a (bin p x) = cut p ((a.val+1)*span N) x - cut p (a.val*span N) x := by
  have z : 0 < span N := by unfold span; omega
  unfold pin cut
  simp only [← Nat.div_lt_iff_lt_mul z,Fin.ext_iff]
  change (if rank p x / span N = a.val then (1:ℝ) else 0) = _
  split_ifs <;> first | omega | norm_num

/-- Some prefix of the time order has a nonzero frequency of absolute size. -/
theorem rank_bias (hp : Function.Injective p) (large : 8192 ≤ N) (h : Safe p) :
    ∃ (t : ℕ) (r : ZMod N), r ≠ 0 ∧ threshold/2 < ‖fourier (cut p t) r‖ := by
  obtain ⟨a,r,hr,w⟩ := bias (by omega) (by simp) (bin_small hp large) (bin_safe h)
  by_contra! none
  let u := (a.val+1)*span N
  let v := a.val*span N
  have e : fourier (fun x => pin a (bin p x)) r =
      fourier (cut p u) r - fourier (cut p v) r := by
    simp only [fourier,coeff,pin_cut,u,v,Complex.ofReal_sub,sub_mul,expect_sub_distrib]
  rw [e] at w
  linarith only [w,norm_sub_le (fourier (cut p u) r) (fourier (cut p v) r),
    none u r hr,none v r hr]

end
end Erdos195.Ripple
