import Erdos195.CapstanCross

/-!
# Cost of a lead at every multiplicative separation

The order on the remote ray need not be radial. The opposite clock
either beats some position in the strip or has an inversion in its
reflected strip, with a matching turn on the first ray.
-/

namespace Erdos195.Capstan
open Erdos195.RayMerge Finset

structure Wheel (q r : Ray) (n : ℕ) : Prop where
  stop : Stop q n
  quiet : Quiet q n
  inj : Function.Injective q
  apart : ∀ u f, 0 < u → 0 < f → q u ≠ r f
  lock : ∀ u f, 0 < u → 0 < f →
    q (2*u+f) < q u → q u < r f → r (u+2*f) < r f

def Receipt (q r : Ray) (n f : ℕ) : Prop :=
  ∃ u, n ≤ u ∧ u ≤ 6*n ∧ q (2*u+f) < q u ∧ (r f < q u ∨ r (u+2*f) < r f)

open Classical in
noncomputable def paid (q r : Ray) (n K : ℕ) : Finset ℕ :=
  (Icc (K+1) (162*K)).filter (Receipt q r n)

variable {q r : Ray} {K n f : ℕ}

theorem mem_paid : f ∈ paid q r n K ↔ K < f ∧ f ≤ 162*K ∧ Receipt q r n f := by
  simp only [paid,mem_filter,mem_Icc]
  exact ⟨fun ⟨⟨a,b⟩,h⟩ => ⟨a,b,h⟩,fun ⟨a,b,h⟩ => ⟨⟨a,b⟩,h⟩⟩

theorem Wheel.turn (h : Wheel q r n) {u : ℕ} (a : n ≤ u) (b : u ≤ 6*n)
    (l : 0 < u) (m : 0 < f) (w : q (2*u+f) ≤ q u) :
    Receipt q r n f := by
  have v := lt_of_le_of_ne w (h.inj.ne (by omega))
  refine ⟨u,a,b,v,?_⟩
  rcases lt_or_gt_of_ne (h.apart _ _ l m) with s|s
  · exact .inr (h.lock _ _ l m v s)
  exact .inl s

/-- At each n ≥ 54k the useful offsets include a point of [k,81k]. -/
theorem Wheel.one (h : Wheel q r n) (k : ℕ) (p : 0 < k) (v : 54*k ≤ n) :
    ∃ f, k ≤ f ∧ f ≤ 81*k ∧ Receipt q r n f := by
  obtain ⟨_,m⟩ := peak q n
  obtain ⟨f,e,u,a,b,c⟩ := m.fault p v h.quiet h.stop
  exact ⟨f,e.start p,(e.bounds p).2,h.turn a b (by omega) (e.bounds p).1 c⟩

/-- No hypothesis anywhere on the distribution of times on r. -/
theorem Wheel.quota (h : Wheel q r n) (z : 108*K ≤ n) :
    K ≤ 17*(paid q r n K).card := by
  by_cases k : K = 0
  · omega
  have b : 2*K ≤ K+17*(paid q r n K).card := by
    refine budget h.quiet h.stop (by omega) _ ?_
    intro f a b c u v w
    exact lt_of_not_ge (fun j => c (mem_paid.mpr
      ⟨a,by omega,h.turn v w (by omega) (by omega) j⟩))
  omega

/-- A lead over the other ray forces distinct reversals with radial
factor at least m on that other ray. -/
theorem Wheel.cost (h : Wheel q r n) (m : ℕ) (z : 108*K ≤ n)
    (gap : m*(162*K) ≤ n)
    (lead : ∀ f, K < f → f ≤ 162*K → ∀ u, n ≤ u → u ≤ 6*n → q u < r f) :
    ∃ S : Finset ℕ, K ≤ 17*S.card ∧ ∀ f ∈ S, K < f ∧ f ≤ 162*K ∧
      ∃ u, n ≤ u ∧ u ≤ 6*n ∧ m*f < u+2*f ∧ q (2*u+f) < q u ∧ r (u+2*f) < r f := by
  refine ⟨_,h.quota z,fun f a => ?_⟩
  obtain ⟨v,w,u,l,t,j,d⟩ := mem_paid.mp a
  have := Nat.mul_le_mul_left m w
  exact ⟨v,w,u,l,t,by omega,j,d.resolve_left (lead f v w u l t).not_gt⟩

end Erdos195.Capstan
