import Erdos195.EscapeDots
import Erdos195.EscapeSquare
import Erdos195.EscapeMenu

/-!
# Unbounded short returns in the absence of 2-adic escape

The square-root and fixed-odd-part conclusions are different assertions,
not a simultaneous restriction on a single triple.
-/

namespace Erdos195.Escape

open Inward

variable {p : Ranking}

theorem square (hp : Function.Injective p) (h : Up p) (he : ¬ Funnel p) :
    ∃ C : ℕ, ∀ B n : ℕ, ∃ x t : ℤ, B < x ∧ 0 < t ∧ t*t ≤ (C:ℤ)*x ∧
      n ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  have hn : ¬ Calm p := fun w => he (w.road hp h).funnel
  unfold Calm at hn
  push Not at hn
  obtain ⟨C,hC⟩ := hn
  refine ⟨C,fun B n => ?_⟩
  obtain ⟨L,hL⟩ := radius hp n
  obtain ⟨x,t,hx,ht,hu,h₁,h₂,_⟩ := hC (B+L+1)
  exact ⟨x,t,by omega,ht,hu,hL _ (by omega),h₁,h₂⟩

theorem finite (hp : Function.Injective p) (h : Up p) (he : ¬ Funnel p)
    (K B n : ℕ) :
    ∃ x t : ℤ, (B:ℤ) < x ∧ 0 < t ∧ ThinStep (width (4*K) 16) t ∧
      2*(K:ℤ)*t ≤ x ∧ n ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  obtain ⟨L,hl⟩ := radius hp n
  let V : ℤ := B+L+1
  have hh : ¬ Stalled p V (4*K) :=
    fun w => he (w.road hp h (by unfold V; omega)).funnel
  unfold Stalled at hh
  push Not at hh
  obtain ⟨x,t,hx,ht,hw,hi,h₁,h₂,_⟩ := hh
  unfold V at hx
  push_cast at hw
  rw [show 4*(K:ℤ)*(2*t) = 4*(2*(K:ℤ)*t) by ring] at hw
  exact ⟨x,t,by omega,ht,hi,by omega,hl _ (by omega),h₁,h₂⟩

/-- A finite binary tree of dyadic restrictions with a single
2-adic limit at each leaf. -/
inductive Bundle : Ranking → Prop where
  | one {p : Ranking} : Funnel p → Bundle p
  | split {p : Ranking} : Bundle (child p 0) → Bundle (child p 1) → Bundle p

theorem Bundle.cluster (h : Bundle p) : ∃ M, Cluster p M := by
  induction h with
  | one e => exact ⟨1,e.single⟩
  | split _ _ ih ih' =>
    obtain ⟨M,hm⟩ := ih
    obtain ⟨N,hn⟩ := ih'
    exact ⟨M+N,hm.join hn⟩

/-- A single *nested* branch where no finite tree suffices. -/
structure Path (p : Ranking) (r : ℕ → ℤ) : Prop where
  bound : ∀ i, 0 ≤ r i ∧ r i < 2^i
  link : ∀ i, r (i+1)%2^i = r i
  bad : ∀ i, ¬ Bundle (zoom p i (r i))

private theorem node (i : ℕ) (u j : ℤ) :
    zoom p (i+1) (u+2^i*j) = child (zoom p i u) j := by
  funext x
  unfold zoom child
  congr 1
  ring

theorem branch (he : ¬ Bundle p) : ∃ r, Path p r := by
  classical
  let flag (q : Ranking) : ℤ := if Bundle (child q 0) then 1 else 0
  let r : ℕ → ℤ := Nat.rec 0 (fun i a => a+2^i*flag (zoom p i a))
  have hs (i : ℕ) : r (i+1) = r i+2^i*flag (zoom p i (r i)) := rfl
  have hb (i : ℕ) : 0 ≤ r i ∧ r i < 2^i := by
    induction i with
    | zero => change 0 ≤ (0:ℤ) ∧ (0:ℤ) < 2^0; norm_num
    | succ i ih =>
      rw [hs,pow_succ]
      unfold flag
      split <;> simp only [mul_zero,mul_one] <;> omega
  refine ⟨r,hb,fun i => ?_,fun i => ?_⟩
  · rw [hs,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (hb i).1 (hb i).2]
  · induction i with
    | zero =>
      have hh : zoom p 0 (r 0) = p := by funext x; simp [zoom,r]
      rwa [hh]
    | succ i ih =>
      rw [hs,node]
      unfold flag
      split
      · next h => exact fun g => ih (.split h g)
      · next h => exact h

variable {r : ℕ → ℤ}

theorem Path.lower (w : Path p r) {i j : ℕ} (h : j ≤ i) :
    r i%2^j = r j := by
  induction i, h using Nat.le_induction with
  | base => exact Int.emod_eq_of_lt (w.bound j).1 (w.bound j).2
  | succ i hi ih =>
    rw [← Int.emod_emod_of_dvd (r (i+1)) (pow_dvd_pow (2:ℤ) hi),w.link,ih]

theorem Up.zoom (h : Up p) (i : ℕ) {u : ℤ} (hu : 0 ≤ u) :
    Up (Erdos195.zoom p i u) := by
  intro a t ha ht
  unfold Erdos195.zoom
  rw [show (2:ℤ)^i*(a+t)+u = 2^i*a+u+2^i*t by ring,
      show (2:ℤ)^i*(a+2*t)+u = 2^i*a+u+2*(2^i*t) by ring,
      show (2:ℤ)^i*(a+3*t)+u = 2^i*a+u+3*(2^i*t) by ring]
  exact h _ _ (by positivity) (by positivity)

theorem Path.fixed (w : Path p r) (hp : Function.Injective p) (h : Up p) (K : ℕ) :
    ∃ z : ℤ, 0 < z ∧ z ≤ 2^55*((K:ℤ)+1) ∧ z%2 = 1 ∧
    ∀ B n m : ℕ, ∃ (x : ℤ) (k : ℕ), (B:ℤ) < x ∧ m ≤ k ∧ x%2^m = r m ∧
      let t := 2^k*z
      2*(K:ℤ)*t ≤ x ∧ n ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  let P (z : ℤ) (i : ℕ) := 0 < z ∧ ∃ (x : ℤ) (k : ℕ), (i:ℤ) < x ∧ i ≤ k ∧
    x%2^i = r i ∧ let t := 2^k*z
    2*(K:ℤ)*t ≤ x ∧ i ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x
  have hw (i : ℕ) : ∃ z : ℤ, |z| ≤ width (4*K) 16 ∧ z%2 = 1 ∧ P z i := by
    have hu := (w.bound i).1
    have hd : (0:ℤ) < 2^i := by positivity
    obtain ⟨x,t,hx,ht,hi,hs,hn,h₁,h₂⟩ :=
      finite (zoom_inj hp i _) (h.zoom i hu) (fun hf => w.bad i (.one hf)) K i i
    obtain ⟨z,hz,ho,j,rfl⟩ := hi.odd ht.ne'
    have hpos : 0 < z := pos_of_mul_pos_right ht (by positivity)
    have hb : (i:ℤ) < 2^i*x := hx.trans_le (le_mul_of_one_le_left (by omega) (by omega))
    refine ⟨z,hz,ho,hpos,r i+2^i*x,i+j,by omega,by omega,?_,?_⟩
    · rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt hu (w.bound i).2]
    · dsimp only
      rw [show 2*(K:ℤ)*(2^(i+j)*z) = 2^i*(2*(K:ℤ)*(2^j*z)) by rw [pow_add]; ring,
          show r i+2^i*x+2*(2^(i+j)*z) = 2^i*(x+2*(2^j*z))+r i by rw [pow_add]; ring,
          show r i+2^i*x+2^(i+j)*z = 2^i*(x+2^j*z)+r i by rw [pow_add]; ring,
          add_comm (r i) (2^i*x)]
      exact ⟨(mul_le_mul_of_nonneg_left hs hd.le).trans (by omega),hn,h₁,h₂⟩
  obtain ⟨z,hz,ho,hr⟩ := recur hw
  obtain ⟨_,_,hz',_⟩ := hr 0
  refine ⟨z,hz',(le_abs_self z).trans (hz.trans (menu K)),ho,fun B n m => ?_⟩
  obtain ⟨i,hi,_,x,k,hx,hk,hm,hu,hn,h₁,h₂⟩ := hr (max B (max n m))
  have hmi : m ≤ i := by omega
  refine ⟨x,k,by omega,by omega,?_,hu,by omega,h₁,h₂⟩
  rw [← Int.emod_emod_of_dvd x (pow_dvd_pow (2:ℤ) hmi),hm,w.lower hmi]

theorem fixed (hp : Function.Injective p) (h : Up p) (he : ∀ M, ¬ Cluster p M) (K : ℕ) :
    ∃ z : ℤ, 0 < z ∧ z ≤ 2^55*((K:ℤ)+1) ∧ z%2 = 1 ∧
    ∀ B n m : ℕ, ∃ (x : ℤ) (k : ℕ), (B:ℤ) < x ∧ m ≤ k ∧
      let t := 2^k*z
      2*(K:ℤ)*t ≤ x ∧ n ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  have hh : ¬ Bundle p := fun w => w.cluster.elim (fun M hm => he M hm)
  obtain ⟨r,hr⟩ := branch hh
  obtain ⟨z,hz,hu,ho,hw⟩ := hr.fixed hp h K
  refine ⟨z,hz,hu,ho,fun B n m => ?_⟩
  obtain ⟨x,k,hx,hk,_,ht⟩ := hw B n m
  exact ⟨x,k,hx,hk,ht⟩

end Erdos195.Escape
