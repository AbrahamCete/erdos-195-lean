import Erdos195.SurfOffice

/-! # The stopping budget pays every nested pool -/

namespace Erdos195.Surf
open Erdos195.Span Flare Finset Swell

variable {b h n k : ℕ} {p : Ranking} {Z : Stop} {r : ℤ} {E : ℝ}

private theorem split_cap (Z : Stop) (E : ℝ) (k : ℕ) (r : ℤ) :
    ∑ x ∈ row Q, E*(Z.part (k+40) (2^k*x+r)).size ≤ Q*(E*(Z.part k r).size) := by
  have hh := (Z.part k r).split_size 40
  simp only [avg,Stop.part_more,show (2:ℤ)^40=Q by decide] at hh
  rw [←mul_sum,(div_eq_iff (by positivity)).mp hh,
    show (Q:ℝ) = 2^40 by exact_mod_cast (show Q=(2:ℤ)^40 by decide)]
  exact le_of_eq (by ring)

theorem Bureau.descend (v : Bureau b h E) (hp : Function.Injective p)
    (h4 : FourFree p)
    (hB : Veil p Z 0 (k+bits b n) h) (hr : 0 ≤ r) :
    Pool n (lane p r (2^k)) (2^bits b n) (E*(Z.part k r).size) := by
  have he : 0 ≤ E := by linarith [v.price]
  have ok (k i : ℕ) (r : ℤ) (hr : 0 ≤ r)
      (w : Veil p Z 0 (k+bits b i) h) (ha : E*(Z.part k r).size < 1) :
      Purse (lane p r (2^k)) (2^bits b i) :=
    v.works (Rill.laneInj hp r (by positivity)) (Rill.laneFree h4 r _)
      (by unfold bits;omega) (w.down hr) ha.le
  induction n generalizing k r with
  | zero =>
    rw [Pool]
    exact ⟨mul_nonneg he (Stop.size_nonneg _),ok _ _ _ hr hB⟩
  | succ n ih =>
    rw [Pool]
    refine ⟨mul_nonneg he (Stop.size_nonneg _),fun ha => ⟨ok _ _ _ hr hB ha,⟨_,rfl⟩,2^bits b n,
      fun x => E*(Z.part (k+40) (2^k*x+r)).size,next_size _ _,by positivity,split_cap Z E k r,?_⟩⟩
    intro x hx i hi
    let a := i*2^bits b (n+1)+x
    have hh : Veil p Z 0 (k+40+bits b n) h := by rw [add_assoc,←next_bits];exact hB
    have hx' : 0 ≤ a := add_nonneg (by positivity) (mem_row.mp hx).1
    have hu := ih hh (show 0 ≤ 2^k*a+r by positivity)
    have hd : 2^(k+40) ∣ (2^k*a+r)-(2^k*x+r) := by
      refine ⟨i*2^bits b n,?_⟩
      unfold a;rw [next_size,pow_add,show (2:ℤ)^40=Q by decide];ring
    have eq : lane (lane p r (2^k)) a Q = lane p (2^k*a+r) (2^(k+40)) := by
      funext y
      unfold lane;rw [pow_add,show (2:ℤ)^40=Q by decide];congr 1;ring
    rw [Stop.part_move hd] at hu
    change Pool n (lane (lane p r (2^k)) a Q) _ _
    rwa [eq]

theorem Bureau.pool (v : Bureau b h E) (hp : Function.Injective p)
    (h4 : FourFree p) (hs : 32*E*Z.size ≤ 1)
    (hB : Veil p Z 0 (bits b n) h) :
    ∃ a : ℝ, a ≤ 1/32 ∧ Pool n p (2^bits b n) a := by
  have hg := v.descend hp h4 (k := 0) (n := n) (by rwa [zero_add]) (r := 0) le_rfl
  rw [show lane p 0 (2^0)=p by ext x;simp [lane],Z.part_zero] at hg
  exact ⟨_,by linarith,hg⟩

end Erdos195.Surf
