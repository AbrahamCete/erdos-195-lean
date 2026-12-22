import Erdos195.SwellOffice

/-! # A single tax covers all the local services used in a crossing -/

namespace Erdos195.Swell
open Erdos195.Span Shoal Flare Finset

def bits (b n : ℕ) := b+40*n

theorem next_bits (b n : ℕ) : bits b (n+1)=40+bits b n := by unfold bits;omega

theorem next_size (b n : ℕ) : (2:ℤ)^bits b (n+1)=Q*2^bits b n := by
  rw [next_bits,pow_add,show (2:ℤ)^40=Q by decide]

variable {Γ : ℕ → ℕ} {b h n k : ℕ} {p : Ranking} {B : Tags}
    {r : ℤ} {E : ℝ}

theorem Office.descend (v : Office Γ b h E) (hp : Function.Injective p)
    (h4 : FourFree p) (ht : Summable (loadAt Γ B))
    (hB : Filed p B 0 (k+bits b n) h) (hr : 0 ≤ r) :
    Pool n (lane p r (2^k)) (2^bits b n) (due Γ B E k r) := by
  have he : 0 ≤ E := by linarith [v.price]
  have ok (k i : ℕ) (r : ℤ) (hr : 0 ≤ r)
      (w : Filed p B 0 (k+bits b i) h) (ha : due Γ B E k r < 1) :
      Purse (lane p r (2^k)) (2^bits b i) :=
    v.works (Rill.laneInj hp r (by positivity)) (Rill.laneFree h4 r _)
      (by unfold bits;omega) (w.restrict hr)
      (tax_small ht he v.weight (ha.le.trans (by norm_num : (1:ℝ) ≤ 8)))
  induction n generalizing k r with
  | zero =>
    rw [Pool]
    exact ⟨due_nonneg he,ok _ _ _ hr hB⟩
  | succ n ih =>
    rw [Pool]
    refine ⟨due_nonneg he,fun ha => ⟨ok _ _ _ hr hB ha,⟨_,rfl⟩,2^bits b n,
      fun x => due Γ B E (k+40) (2^k*x+r),next_size _ _,by positivity,due_q ht he k r,?_⟩⟩
    intro x hx i hi
    let a := i*2^bits b (n+1)+x
    have hh : Filed p B 0 (k+40+bits b n) h := by rw [add_assoc,←next_bits];exact hB
    have hx' : 0 ≤ a := add_nonneg (by positivity) (mem_row.mp hx).1
    have hu := ih hh (show 0 ≤ 2^k*a+r by positivity)
    have hd : 2^(k+40) ∣ (2^k*a+r)-(2^k*x+r) := by
      refine ⟨i*2^bits b n,?_⟩
      unfold a;rw [next_size,pow_add,show (2:ℤ)^40=Q by decide];ring
    have eq : lane (lane p r (2^k)) a Q = lane p (2^k*a+r) (2^(k+40)) := by
      funext y
      unfold lane;rw [pow_add,show (2:ℤ)^40=Q by decide];congr 1;ring
    rw [due_eq hd] at hu
    change Pool n (lane (lane p r (2^k)) a Q) _ _
    rwa [eq]

theorem Office.pool (v : Office Γ b h E) (hp : Function.Injective p)
    (h4 : FourFree p) (hs : Small Γ B (256*E))
    (hB : Filed p B 0 (bits b n) h) :
    ∃ a : ℝ, a ≤ 1/32 ∧ Pool n p (2^bits b n) a := by
  obtain ⟨ht,hh⟩ := due_first (by linarith [v.price] : 0 < E) hs
  have hg := v.descend hp h4 ht (k := 0) (n := n) (by rwa [zero_add]) (r := 0) le_rfl
  rw [show lane p 0 (2^0)=p by ext x;simp [lane]] at hg
  exact ⟨_,hh,hg⟩

end Erdos195.Swell
